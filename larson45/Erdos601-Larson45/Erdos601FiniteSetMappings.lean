import Erdos601ParallelAntichains

/-! Cofinite covers and full free sets for finite set mappings. -/
namespace Erdos601.FiniteSetMappings

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

variable {V : Type u}

private def frontier (f : V → Finset V) (a : V) : ℕ → Set V
  | 0 => {a}
  | n + 1 => ⋃ x ∈ frontier f a n, (f x : Set V)

private def closure (f : V → Finset V) (a : V) : Set V := ⋃ n, frontier f a n

private theorem closure_countable (f : V → Finset V) (a : V) : (closure f a).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact countable_singleton a
  | succ n ih => exact ih.biUnion (fun x _ => (f x).finite_toSet.countable)

private theorem closure_contains_self (f : V → Finset V) (a : V) : a ∈ closure f a :=
  mem_iUnion.mpr ⟨0, mem_singleton a⟩

private theorem closure_follows {f : V → Finset V} {a x y : V} (hx : x ∈ closure f a)
    (hy : y ∈ f x) : y ∈ closure f a := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n + 1, mem_iUnion₂.mpr ⟨x, hn, hy⟩⟩

/-- Orientation towards the earlier of two vertices in a suitable well-order
keeps the preceding neighbors finite. The order puts each countable batch
in a sequence of natural-number indices. -/
theorem order_finite_neighbors [LinearOrder V] [WellFoundedLT V] (f : V → Finset V) :
    ∃ tag : V ↪ (V ×ₗ ℕ),
      ∀ y, {x | tag x < tag y ∧ (x ∈ f y ∨ y ∈ f x)}.Finite := by
  classical
  let wf : WellFounded ((· < ·) : V → V → Prop) := wellFounded_lt
  let entries (x : V) : Set V := {a | x ∈ closure f a}
  have nonempty (x : V) : (entries x).Nonempty := ⟨x, closure_contains_self f x⟩
  let entry (x : V) := wf.min (entries x) (nonempty x)
  have found (x : V) : x ∈ closure f (entry x) := wf.min_mem (entries x) (nonempty x)
  have follows {x y : V} (hy : y ∈ f x) : entry y ≤ entry x := by
    apply le_of_not_gt
    exact (wf.not_lt_min (entries y) (closure_follows (found x) hy) : ¬ entry x < entry y)
  let Batch (a : V) := {x : V // entry x = a}
  have cardBatch (a : V) : Countable (Batch a) := by
    have sub : {x | entry x = a} ⊆ closure f a := by
      intro x hx
      exact (show entry x = a from hx) ▸ found x
    exact ((closure_countable f a).mono sub).to_subtype
  have embeds (a : V) : ∃ g : Batch a → ℕ, Function.Injective g := by
    let := cardBatch a
    exact exists_injective_nat (Batch a)
  choose serial serial_inj using embeds
  let index (x : V) : ℕ := serial (entry x) ⟨x, rfl⟩
  have index_eq (x a : V) (h : entry x = a) : serial a ⟨x, h⟩ = index x := by
    subst a
    rfl
  let key (x : V) : V ×ₗ ℕ := toLex (entry x, index x)
  have key_inj : Function.Injective key := by
    intro x y h
    have h' : (entry x, index x) = (entry y, index y) := congrArg ofLex h
    have head := congrArg Prod.fst h'
    have tail := congrArg Prod.snd h'
    have hserial : serial (entry y) ⟨x, head⟩ = serial (entry y) ⟨y, rfl⟩ := by
      rw [index_eq x (entry y) head]
      exact tail
    exact congrArg Subtype.val (serial_inj _ hserial)
  refine ⟨⟨key, key_inj⟩, fun y => ?_⟩
  have serial_finite : (serial (entry y) ⁻¹' Iio (index y)).Finite :=
    (finite_Iio _).preimage (serial_inj _).injOn
  apply ((f y).finite_toSet.union (serial_finite.image Subtype.val)).subset
  rintro x ⟨before, hx | hy⟩
  · exact Or.inl hx
  · rcases Prod.Lex.lt_iff.mp before with forward | ⟨eq, less⟩
    · exact ((follows hy).not_gt forward).elim
    · refine Or.inr ⟨⟨x, eq⟩, ?_, rfl⟩
      change serial (entry y) ⟨x, eq⟩ < index y
      rw [index_eq x (entry y) eq]
      exact less

/-- Finite backwards neighborhoods of a well-order admit natural-number
levels by taking the maximum of the finitely many predecessor levels. -/
theorem level_orientation [LinearOrder V] [WellFoundedLT V] (f : V → Finset V)
    (noSelf : ∀ x, x ∉ f x) :
    ∃ edge : V → V → Prop, ∃ height : V → ℕ,
      (∀ y, {x | edge x y}.Finite) ∧
      (∀ ⦃x y⦄, edge x y → height x < height y) ∧
      (∀ ⦃x y⦄, y ∈ f x → edge x y ∨ edge y x) := by
  classical
  obtain ⟨tag, finite⟩ := order_finite_neighbors f
  let edge (x y : V) := tag x < tag y ∧ (x ∈ f y ∨ y ∈ f x)
  let past (y : V) := (finite y).toFinset
  let wf : WellFounded edge := (InvImage.wf tag wellFounded_lt).mono (fun _ _ h => h.1)
  let step (y : V) (earlier : ∀ x, edge x y → ℕ) : ℕ :=
    (past y).attach.sup (fun x => earlier x.val ((finite y).mem_toFinset.mp x.property)) + 1
  let height := wf.fix (C := fun _ => ℕ) step
  refine ⟨edge, height, finite, ?_, ?_⟩
  · intro x y h
    have eq := wf.fix_eq (C := fun _ => ℕ) step y
    change height y = step y (fun x _ => height x) at eq
    rw [eq]
    have hit : x ∈ past y := (finite y).mem_toFinset.mpr h
    have le := Finset.le_sup
      (f := fun z : ↥(past y) => height z.val) (Finset.mem_attach (past y) ⟨x, hit⟩)
    exact Nat.lt_succ_of_le le
  · intro x y hy
    rcases lt_trichotomy (tag x) (tag y) with h | eq | h
    · exact Or.inl ⟨h, Or.inr hy⟩
    · exact (noSelf x ((tag.injective eq).symm ▸ hy)).elim
    · exact Or.inr ⟨h, Or.inl hy⟩

/-- Absence of a cofinite smaller-piece cover of the block indices is exactly
the full free-set property for finite set mappings on the ordinal product. -/
theorem no_cover_iff_full_free_sets {κ : Cardinal.{u}} (cof : ℵ₀ < κ.ord.cof)
    (β : Ordinal.{u}) (size : #(β.ToType ×ₗ κ.ord.ToType) ≤ κ) :
    (¬ OmissionProtection.HasCover (V := β.ToType) κ.ord.ToType ℵ₀ β) ↔
      ∀ f : (β.ToType ×ₗ κ.ord.ToType) → Finset (β.ToType ×ₗ κ.ord.ToType),
        (∀ x, x ∉ f x) → ∃ A : Set (β.ToType ×ₗ κ.ord.ToType),
          (∀ x ∈ A, ∀ y ∈ A, y ∉ f x) ∧ κ.ord * β ≤ inheritedType A := by
  constructor
  · intro noCover f noSelf
    obtain ⟨edge, height, finite, deeper, orient⟩ := level_orientation f noSelf
    obtain ⟨A, free, large⟩ := ParallelAntichains.ordinal_free_of_no_cover cof
      (Cardinal.mk_ord_toType κ).le β noCover edge height deeper finite
    refine ⟨A, ?_, large⟩
    intro x hx y hy conflict
    exact (orient conflict).elim (free x hx y hy) (free y hy x hx)
  · intro all cover
    obtain ⟨f, noSelf, bad⟩ := ParallelAntichains.bad_finite_map_of_cover
      (cof.le.trans (Ordinal.cof_ord_le κ)) β size cover
    obtain ⟨A, free, large⟩ := all f noSelf
    exact (bad A free).not_ge large

end Erdos601.FiniteSetMappings

#print axioms Erdos601.FiniteSetMappings.order_finite_neighbors
#print axioms Erdos601.FiniteSetMappings.level_orientation
#print axioms Erdos601.FiniteSetMappings.no_cover_iff_full_free_sets
