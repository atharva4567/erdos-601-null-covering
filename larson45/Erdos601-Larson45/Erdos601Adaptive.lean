import Erdos601Graph
import Erdos601NullCovering
import Mathlib.SetTheory.Ordinal.Principal

/-! Simultaneous antichains and preservation of full ordinal reservoirs.
No CH, forcing, or assumed partition relation. -/
namespace Erdos601.Adaptive
open Set
open scoped Ordinal Cardinal
universe u
variable {V : Type u}

/-- Finite supports admit a pool with only countable fibers off a finite core. -/
theorem clean_support [DecidableEq V] (n : ℕ) (B : Set V) (big : ¬ B.Countable)
    (s : V → Finset V) (bd : ∀ x ∈ B, (s x).card ≤ n) :
    ∃ P ⊆ B, ¬P.Countable ∧ ∃ F : Finset V, ∀ z ∉ F, {x ∈ P | z ∈ s x}.Countable := by
  induction n generalizing s B with
  | zero =>
    refine ⟨B, Subset.rfl, big, ∅, fun z _ ↦ (countable_empty).mono ?_⟩
    rintro x ⟨hx,hz⟩
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (bd x hx))
    simp [he] at hz
  | succ n ih =>
    by_cases h : ∀ z, {x ∈ B | z ∈ s x}.Countable
    · exact ⟨B, Subset.rfl, big, ∅, fun z _ ↦ h z⟩
    push Not at h
    obtain ⟨a,ha⟩ := h
    obtain ⟨P,hP,hb,F,hF⟩ := ih _ ha (fun x ↦ (s x).erase a)
      (fun x hx ↦ Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hx.2).trans_le (bd x hx.1)))
    refine ⟨P, fun _ hx ↦ (hP hx).1, hb, insert a F, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, not_or] at hz
    apply (hF z hz.2).mono
    exact fun x hx ↦ ⟨hx.1, Finset.mem_erase.mpr ⟨hz.1,hx.2⟩⟩

theorem clean_pool [DecidableEq V] (B : Set V) (big : ¬B.Countable) (s : V → Finset V) :
    ∃ P ⊆ B, ¬P.Countable ∧ ∃ F : Finset V, ∀ z ∉ F, {x ∈ P | z ∈ s x}.Countable := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ¬ {x ∈ B | (s x).card ≤ n}.Countable := by
    by_contra! h
    apply big
    apply (countable_iUnion h).mono
    exact fun x hx ↦ mem_iUnion.mpr ⟨(s x).card, hx, le_rfl⟩
  obtain ⟨P,hP,hb,hF⟩ := clean_support n _ hn s (fun _ hx ↦ hx.2)
  exact ⟨P,fun _ hx ↦ (hP hx).1,hb,hF⟩

abbrev Index := (ω₁ : Ordinal.{0}).ToType

theorem index_uncountable : ¬ (univ : Set Index).Countable := by
  rw [countable_univ_iff, ← Cardinal.mk_le_aleph0_iff]
  simp only [Index, Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one.not_ge

theorem past_countable (i : Index) : (Iio i).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  have h := Cardinal.lt_omega_iff_card_lt.mp (Ordinal.typein_lt_self i)
  rw [← Ordinal.type_Iio_lt, Ordinal.card_type] at h
  exact Cardinal.lt_aleph_one_iff.mp h

theorem schedule : Nonempty (Index ≃ Index × ℕ) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
  unfold Index
  rw [Cardinal.mk_toType, Ordinal.card_omega]
  exact (Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le
    Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_ne_zero).symm

/-- A direct simultaneous finite-support free selection. -/
theorem free_grid (B : ℕ → Set V) (big : ∀ n, ¬(B n).Countable)
    (s : V → Finset V) :
    ∃ f : Index × ℕ → V, (∀ i, f i ∈ B i.2) ∧
      ∀ i j, i ≠ j → f i ∉ s (f j) := by
  classical
  obtain ⟨e⟩ := schedule
  choose P sub large F clean using fun n ↦ clean_pool (B n) (big n) s
  let C : Set V := ⋃ n, (F n : Set V)
  have hc : C.Countable := countable_iUnion (fun n ↦ (F n).countable_toSet)
  let D := {x : V // x ∉ C}
  have fresh (i : Index) (p : ∀ j : Index, j < i → D) :
      ∃ y : D, y.val ∈ P (e i).2 ∧ ∀ j (h : j < i),
        y.val ∉ s (p j h).val ∧ (p j h).val ∉ s y.val := by
    let n := (e i).2
    let _ : Countable (Iio i) := (past_countable i).to_subtype
    let old (j : Iio i) := p j.val j.property
    let bad (j : Iio i) := (s (old j).val : Set V) ∪ {x ∈ P n | (old j).val ∈ s x}
    have hb (j : Iio i) : (bad j).Countable :=
      (s (old j).val).countable_toSet.union (clean n _ (fun h ↦
        (old j).property (mem_iUnion.mpr ⟨n,h⟩)))
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp (show ¬P n ⊆ C ∪ ⋃ j, bad j from
      fun h ↦ large n ((hc.union (countable_iUnion hb)).mono h))
    refine ⟨⟨x,fun h ↦ hout (Or.inl h)⟩,hx,fun j h ↦ ?_⟩
    have hn : x ∉ bad ⟨j,h⟩ := fun k ↦ hout (Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,k⟩))
    exact ⟨fun k ↦ hn (Or.inl k), fun k ↦ hn (Or.inr ⟨hx,k⟩)⟩
  let step := fun i p ↦ (fresh i p).choose
  let g := wellFounded_lt.fix (C := fun _ : Index ↦ D) step
  have spec (i : Index) : (g i).val ∈ P (e i).2 ∧ ∀ j < i,
      (g i).val ∉ s (g j).val ∧ (g j).val ∉ s (g i).val := by
    have he : g i = step i (fun j _ ↦ g j) := WellFounded.fix_eq _ _ _
    exact he.symm ▸ (fresh i (fun j _ ↦ g j)).choose_spec
  refine ⟨fun i ↦ (g (e.symm i)).val, ?_, ?_⟩
  · intro i
    simpa using sub _ (spec (e.symm i)).1
  · intro i j hij
    rcases lt_or_gt_of_ne (e.symm.injective.ne hij) with h | h
    · exact ((spec _).2 _ h).2
    · exact ((spec _).2 _ h).1

/-- Closed neighborhood of a set, including the selected vertices. -/
def closed (G : SimpleGraph V) (S : Set V) : Set V :=
  {z | ∃ x ∈ S, x = z ∨ G.Adj x z}

theorem common_countable {p : V → List V} (last : ∀ x, (p x).getLast? = some x)
    {S T : Set V} (small : S.Countable)
    (anti : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬(pathComparability p).Adj x y) :
    (closed (pathComparability p) S ∩ closed (pathComparability p) T).Countable := by
  have hc : (⋃ x ∈ S, {z | z ∈ p x}).Countable :=
    small.biUnion (fun x _ ↦ (List.finite_toSet (p x)).countable)
  apply hc.mono
  rintro z ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
  obtain ⟨hne,hn⟩ := anti x hx y hy
  refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
  have hz := List.mem_of_getLast? (last z)
  rcases ex with rfl | h | h
  · exact hz
  · rcases ey with rfl | k | k
    · exact (hn (Or.inl h)).elim
    · exact ((PathAncestor.predecessor_comparable h k).elim hne hn).elim
    · exact (hn (Or.inl ⟨h.1.trans k.1,hne⟩)).elim
  · exact h.1.subset hz

theorem history_family {G : SimpleGraph V} (ray : Rayless G)
    (B : ℕ → Set V) (big : ∀ n, ¬(B n).Countable) :
    ∃ (p : V → List V) (T : Set (List V)) (H : Index → Set V),
      PathForest G T ∧ (∀ x, p x ∈ T ∧ (p x).getLast? = some x) ∧
      G ≤ pathComparability p ∧ Rayless (pathComparability p) ∧
      (∀ i, (H i).Countable ∧ (H i).Infinite ∧ ∀ n, (H i ∩ B n).Nonempty) ∧
      GraphIndependent (pathComparability p) (⋃ i, H i) ∧
      ∀ i j, i ≠ j → Disjoint (H i) (H j) ∧
        (closed (pathComparability p) (H i) ∩ closed (pathComparability p) (H j)).Countable := by
  classical
  obtain ⟨T,p,hT,hp,hsub,hr⟩ := exists_normal_rayless_comparability ray
  obtain ⟨f,hf,hfree⟩ := free_grid B big (fun x ↦ (p x).toFinset)
  let H (i : Index) := range (fun n ↦ f (i,n))
  have hc (i : Index) : (H i).Countable := countable_range _
  have avoid (i j : Index × ℕ) (h : i ≠ j) : ¬ p (f i) <+: p (f j) := by
    intro hpre
    exact hfree i j h (List.mem_toFinset.mpr (hpre.subset (List.mem_of_getLast? (hp _).2)))
  have hind : GraphIndependent (pathComparability p) (⋃ i, H i) := by
    intro x y hx hy h
    obtain ⟨i,n,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j,m,rfl⟩ := mem_iUnion.mp hy
    have ne : (i,n) ≠ (j,m) := fun eq ↦ h.ne (congrArg f eq)
    exact h.elim (fun k ↦ avoid _ _ ne k.1) (fun k ↦ avoid _ _ ne.symm k.1)
  have hinf (i : Index) : (H i).Infinite := by
    apply infinite_range_of_injective
    intro n m hnm
    by_contra ne
    exact avoid (i,n) (i,m) (fun e ↦ ne (congrArg Prod.snd e))
      (by rw [show f (i,n) = f (i,m) from hnm])
  refine ⟨p,T,H,hT,hp,hsub,hr,fun i ↦ ⟨hc i,hinf i,fun n ↦
    ⟨f (i,n),⟨n,rfl⟩,hf (i,n)⟩⟩,hind,?_⟩
  intro i j h
  have dis : Disjoint (H i) (H j) := by
    apply disjoint_left.mpr
    rintro x ⟨n,rfl⟩ ⟨m,he⟩
    exact avoid (j,m) (i,n) (fun eq ↦ h (congrArg Prod.fst eq.symm))
      (by rw [show f (j,m) = f (i,n) from he])
  refine ⟨dis,common_countable (fun x ↦ (hp x).2) (hc i) ?_⟩
  rintro x hx y hy
  exact ⟨fun eq ↦ disjoint_left.mp dis (eq ▸ hx) hy,
    hind (mem_iUnion.mpr ⟨i,hx⟩) (mem_iUnion.mpr ⟨j,hy⟩)⟩

noncomputable def threshold : Ordinal.{u} := ω₁ ^ (ω + 2 : Ordinal.{u})

theorem threshold_power : threshold.{u} = ω ^ (ω₁ * (ω + 2) : Ordinal.{u}) := by
  have h : (ω : Ordinal.{u}) ^ ω₁ = ω₁ := by
    apply le_antisymm
    · apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero
        (Cardinal.isSuccLimit_omega 1)).2
      intro a ha
      exact (Ordinal.isPrincipal_opow_omega 1 Ordinal.omega0_lt_omega_one ha).le
    · exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0
  rw [Ordinal.opow_mul, h]
  rfl

section Reservoir
variable [LinearOrder V] [WellFoundedLT V]

theorem small_ne {S : Set V} (h : S.Countable) : inheritedType S ≠ threshold := by
  intro he
  have hlt : inheritedType S < ω₁ := by
    apply Cardinal.lt_omega_iff_card_lt.mpr
    rw [inheritedType, Ordinal.card_type]
    exact Cardinal.lt_aleph_one_iff.mpr (Cardinal.le_aleph0_iff_set_countable.mpr h)
  rw [he, threshold_power] at hlt
  have hb : (ω₁ : Ordinal.{u}) ≤ ω₁ * (ω + 2) :=
    by
      have h : (1 : Ordinal.{u}) ≤ ω + 2 :=
        Ordinal.one_lt_omega0.le.trans le_self_add
      simpa only [mul_one] using mul_le_mul_right h (ω₁ : Ordinal.{u})
  exact hlt.not_ge (hb.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))

theorem full_union (S T : Set V) (h : inheritedType (S ∪ T) = threshold) :
    inheritedType S = threshold ∨ inheritedType T = threshold := by
  rw [threshold_power] at *
  exact omega_power_union _ _ _ h

/-- At most one history can destroy a given full reservoir. -/
theorem bad_unique {I : Type*} (C : I → Set V)
    (common : ∀ i j, i ≠ j → (C i ∩ C j).Countable)
    (R : Set V) (full : inheritedType R = threshold) :
    {i | inheritedType (R \ C i) ≠ threshold}.Subsingleton := by
  intro i hi j hj
  by_contra ne
  have he : ((R \ C i) ∪ (R \ C j)) ∪ (R ∩ (C i ∩ C j)) = R := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    tauto
  rcases full_union _ _ (he.symm ▸ full : inheritedType
      (((R \ C i) ∪ (R \ C j)) ∪ (R ∩ (C i ∩ C j))) = threshold) with h | h
  · exact (full_union _ _ h).elim hi hj
  · exact small_ne ((common i j ne).mono inter_subset_right) h

theorem preserve_all {I : Type*} [Countable I] (C : Index → Set V)
    (common : ∀ i j, i ≠ j → (C i ∩ C j).Countable)
    (R : I → Set V) (full : ∀ m, inheritedType (R m) = threshold) :
    {i | ∃ m, inheritedType (R m \ C i) ≠ threshold}.Countable ∧
      ∃ i, ∀ m, inheritedType (R m \ C i) = threshold := by
  let bad := {i | ∃ m, inheritedType (R m \ C i) ≠ threshold}
  have hc : bad.Countable := by
    apply (countable_iUnion (fun m ↦ (bad_unique C common (R m) (full m)).countable)).mono
    rintro i ⟨m,h⟩
    exact mem_iUnion.mpr ⟨m,h⟩
  refine ⟨hc,?_⟩
  by_contra! h
  exact index_uncountable (hc.mono (fun i _ ↦ h i))

theorem adaptive_histories {G : SimpleGraph V} (ray : Rayless G)
    (B : ℕ → Set V) (big : ∀ n, ¬(B n).Countable)
    (R : ℕ → Set V) (full : ∀ m, inheritedType (R m) = threshold) :
    ∃ (p : V → List V) (T : Set (List V)) (H : Index → Set V),
      PathForest G T ∧ (∀ x, p x ∈ T ∧ (p x).getLast? = some x) ∧
      G ≤ pathComparability p ∧ Rayless (pathComparability p) ∧
      (∀ i, (H i).Countable ∧ (H i).Infinite ∧ ∀ n, (H i ∩ B n).Nonempty) ∧
      GraphIndependent (pathComparability p) (⋃ i, H i) ∧
      (∀ i j, i ≠ j → Disjoint (H i) (H j) ∧
        (closed (pathComparability p) (H i) ∩ closed (pathComparability p) (H j)).Countable) ∧
      (∀ m, {i | inheritedType (R m \ closed (pathComparability p) (H i)) ≠
        threshold}.Subsingleton) ∧
      {i | ∃ m, inheritedType (R m \ closed (pathComparability p) (H i)) ≠ threshold}.Countable ∧
      ∃ i, ∀ m, inheritedType (R m \ closed (pathComparability p) (H i)) = threshold := by
  obtain ⟨p,T,H,hT,hp,hs,hr,hH,ha,hd⟩ := history_family ray B big
  let C (i : Index) := closed (pathComparability p) (H i)
  have common : ∀ i j, i ≠ j → (C i ∩ C j).Countable := fun i j h ↦ (hd i j h).2
  exact ⟨p,T,H,hT,hp,hs,hr,hH,ha,hd,fun m ↦ bad_unique C common _ (full m),
    preserve_all C common R full⟩

/-- Keep a previously assigned independent range. Only the remaining
candidate pools and reservoirs have to be large. -/
theorem over_base {G : SimpleGraph V} (ray : Rayless G)
    (A : Set V) (hi : GraphIndependent G A) (B R : ℕ → Set V)
    (big : ∀ n, ¬(B n \ closed G A).Countable)
    (full : ∀ m, inheritedType (R m \ closed G A) = threshold) :
    ∃ S : Set V, S.Countable ∧ Disjoint A S ∧ GraphIndependent G (A ∪ S) ∧
      (∀ n, (S ∩ B n).Nonempty) ∧
      ∀ m, inheritedType (R m \ closed G (A ∪ S)) = threshold := by
  obtain ⟨p,_,H,_,_,hs,_,hh,ha,_,_,_,i,hg⟩ :=
    adaptive_histories ray _ big _ full
  let S := H i \ closed G A
  have sep {x y} (hx : x ∈ A) (hy : y ∈ S) : ¬ G.Adj x y :=
    fun e ↦ hy.2 ⟨x,hx,Or.inr e⟩
  refine ⟨S, (hh i).1.mono sdiff_subset, disjoint_left.mpr
    (fun x hx hy ↦ hy.2 ⟨x,hx,Or.inl rfl⟩), ?_, ?_, ?_⟩
  · rintro x y (hx | hx) (hy | hy) h
    · exact hi hx hy h
    · exact sep hx hy h
    · exact sep hy hx h.symm
    · exact ha (mem_iUnion.mpr ⟨i,hx.1⟩) (mem_iUnion.mpr ⟨i,hy.1⟩) (hs h)
  · intro n
    obtain ⟨x,hx,hb,hout⟩ := (hh i).2.2 n
    exact ⟨x,⟨hx,hout⟩,hb⟩
  · intro m
    have lower : ((R m \ closed G A) \ closed (pathComparability p) (H i)) ⊆
        R m \ closed G (A ∪ S) := by
      rintro x ⟨⟨hx,ho⟩,ht⟩
      refine ⟨hx,?_⟩
      rintro ⟨y,hy | hy,h⟩
      · exact ho ⟨y,hy,h⟩
      · exact ht ⟨y,hy.1,h.imp_right (fun e ↦ hs e)⟩
    have upper : (R m \ closed G (A ∪ S)) ⊆ R m \ closed G A := by
      rintro x ⟨hx,ho⟩
      exact ⟨hx, fun ⟨y,hy,h⟩ ↦ ho ⟨y,Or.inl hy,h⟩⟩
    exact le_antisymm ((Ordinal.type_mono upper).trans (full m).le)
      ((hg m).ge.trans (Ordinal.type_mono lower))

end Reservoir

/-- A finite veto protects an uncountable pool from every countable
extension respecting it. The supports are the outgoing neighbors only. -/
theorem protect_pool {G : SimpleGraph V} (s : V → Finset V)
    (orient : ∀ x y, G.Adj x y → x ∈ s y ∨ y ∈ s x)
    (sound : ∀ x y, y ∈ s x → G.Adj x y)
    (A B : Set V) (big : ¬(B \ closed G A).Countable) :
    ∃ F : Finset V, Disjoint (F : Set V) A ∧
      ∀ W : Set V, W.Countable → Disjoint (F : Set V) W →
        ¬ (B \ closed G W).Countable := by
  classical
  obtain ⟨P,hp,hl,F,hf⟩ := clean_pool _ big s
  refine ⟨F.filter (· ∉ A), disjoint_left.mpr (fun x h k ↦ (Finset.mem_filter.mp h).2 k), ?_⟩
  intro W hw hd hsmall
  have fiber (z : V) (hz : z ∈ W) : {x ∈ P | z ∈ s x}.Countable := by
    by_cases h : z ∈ A
    · apply countable_empty.mono
      rintro x ⟨hx,he⟩
      exact ((hp hx).2 ⟨z,h,Or.inr (sound _ _ he).symm⟩).elim
    exact hf z (fun k ↦ disjoint_left.mp hd (Finset.mem_filter.mpr ⟨k,h⟩) hz)
  have hout : (⋃ z ∈ W, (s z : Set V)).Countable :=
    hw.biUnion (fun z _ ↦ (s z).countable_toSet)
  have hin : (⋃ z ∈ W, {x ∈ P | z ∈ s x}).Countable := hw.biUnion fiber
  apply hl
  apply (hsmall.union (hw.union (hout.union hin))).mono
  intro x hx
  by_cases h : x ∈ closed G W
  · right
    obtain ⟨z,hz,rfl | he⟩ := h
    · exact Or.inl hz
    right
    rcases orient _ _ he with h | h
    · exact Or.inr (mem_iUnion₂.mpr ⟨z,hz,hx,h⟩)
    · exact Or.inl (mem_iUnion₂.mpr ⟨z,hz,h⟩)
  exact Or.inl ⟨(hp hx).1,h⟩

/-- Countably many successive binary concentrations cannot retain
uncountably many rows carrying distinct reals. -/
theorem no_row_fusion {I : Type*} (r : I → ℕ → Bool) (inj : Function.Injective r)
    (U : Set I) (many : ¬U.Countable)
    (bits : ∀ n, ∃ b, {i ∈ U | r i n ≠ b}.Countable) : False := by
  choose b hb using bits
  have single : {i | r i = b}.Subsingleton := fun i hi j hj ↦
    inj ((show r i = b from hi).trans (show r j = b from hj).symm)
  apply many
  apply (single.countable.union (countable_iUnion hb)).mono
  intro i hi
  by_cases h : r i = b
  · exact Or.inl h
  obtain ⟨n,hn⟩ := Function.ne_iff.mp h
  exact Or.inr (mem_iUnion.mpr ⟨n,hi,hn⟩)

end Erdos601.Adaptive

#print axioms Erdos601.Adaptive.clean_support
#print axioms Erdos601.Adaptive.clean_pool
#print axioms Erdos601.Adaptive.index_uncountable
#print axioms Erdos601.Adaptive.past_countable
#print axioms Erdos601.Adaptive.schedule
#print axioms Erdos601.Adaptive.free_grid
#print axioms Erdos601.Adaptive.common_countable
#print axioms Erdos601.Adaptive.history_family
#print axioms Erdos601.Adaptive.threshold_power
#print axioms Erdos601.Adaptive.small_ne
#print axioms Erdos601.Adaptive.full_union
#print axioms Erdos601.Adaptive.bad_unique
#print axioms Erdos601.Adaptive.preserve_all
#print axioms Erdos601.Adaptive.adaptive_histories
#print axioms Erdos601.Adaptive.over_base
#print axioms Erdos601.Adaptive.protect_pool
#print axioms Erdos601.Adaptive.no_row_fusion
