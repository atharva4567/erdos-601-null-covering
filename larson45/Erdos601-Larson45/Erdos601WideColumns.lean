import Erdos601Graph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Prod.Lex
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Cardinal.Regular

/-! The reverse product at regular cardinals strictly above `ℵ₁`.
The proof works on the column indices and then returns to the original graph. -/

namespace Erdos601.WideColumns

open Set Ordinal Cardinal
open scoped Cardinal Ordinal

universe u

noncomputable section

private abbrev Index (c : Cardinal.{u}) := c.ord.ToType

/-- A countable-valued set mapping on a regular cardinal above `ℵ₁`
has a free set of the full cardinality. -/
theorem countable_free_set {c : Cardinal.{u}} (regular : c.IsRegular) (large : ℵ₁ < c)
    (forbidden : Index c → Set (Index c)) (countable : ∀ i, (forbidden i).Countable) :
    ∃ S : Set (Index c), #S = c ∧
      ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → y ∉ forbidden x := by
  classical
  have size : #(Index c) = c := by simp [Index]
  have smallNat : ℵ₀ < c := aleph0_lt_aleph_one.trans large
  have chooseIndex (i : Index c) (previous : ∀ j < i, Index c) :
      ∃ a : Index c, ∀ j (h : j < i), a ∉ insert (previous j h) (forbidden (previous j h)) := by
    let bad (j : Iio i) : Set (Index c) := insert (previous j j.property) (forbidden (previous j j.property))
    have earlySize : #(Iio i) < c := by
      simpa only [size] using
        (Cardinal.mk_Iio_lt i (by rw [size, Ordinal.type_toType]))
    have bound : #(⋃ j, bad j) < c :=
      (card_iUnion_lt_iff_forall_of_isRegular regular earlySize).mpr
        fun j ↦ ((countable (previous j j.property)).insert _).le_aleph0.trans_lt smallNat
    have proper : (⋃ j, bad j) ≠ Set.univ := by
      intro all
      rw [all, mk_univ, size] at bound
      exact (lt_irrefl c) bound
    obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).mp proper
    exact ⟨a, fun j h badMem ↦ ha (mem_iUnion.mpr ⟨⟨j, h⟩, badMem⟩)⟩
  let pick : Index c → Index c := wellFounded_lt.fix fun i previous ↦ (chooseIndex i previous).choose
  have pickAvoids {j i : Index c} (h : j < i) : pick i ∉ insert (pick j) (forbidden (pick j)) := by
    have step : pick i = (chooseIndex i (fun k _ ↦ pick k)).choose :=
      wellFounded_lt.fix_eq _ i
    rw [step]
    exact (chooseIndex i (fun k _ ↦ pick k)).choose_spec j h
  have pickInj : Function.Injective pick := by
    intro i j same
    rcases lt_trichotomy i j with h | h | h
    · exact (pickAvoids h (same ▸ mem_insert (pick i) (forbidden (pick i)))).elim
    · exact h
    · exact (pickAvoids h (same.symm ▸ mem_insert (pick j) (forbidden (pick j)))).elim
  have colorSize : #(Index (ℵ₁ : Cardinal.{u})) = ℵ₁ := by simp [Index]
  have chooseColor (i : Index c) (previous : ∀ j < i, Index (ℵ₁ : Cardinal.{u})) :
      ∃ color, ∀ j (lt : j < i), pick j ∈ forbidden (pick i) → previous j lt ≠ color := by
    let earlier : Set (Iio i) := {j | pick j ∈ forbidden (pick i)}
    have small : earlier.Countable :=
      (countable (pick i)).preimage (pickInj.comp Subtype.val_injective)
    let colors : Set (Index (ℵ₁ : Cardinal.{u})) := (fun (j : Iio i) ↦ previous j j.property) '' earlier
    have proper : colors ≠ Set.univ := by
      have bound := (small.image (fun (j : Iio i) ↦ previous j j.property)).le_aleph0
      change #colors ≤ ℵ₀ at bound
      intro all
      rw [all, mk_univ, colorSize] at bound
      exact aleph0_lt_aleph_one.not_ge bound
    obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp proper
    refine ⟨k, fun j lt member eq ↦ hk ?_⟩
    exact ⟨⟨j, lt⟩, member, eq⟩
  let paint : Index c → Index (ℵ₁ : Cardinal.{u}) :=
    wellFounded_lt.fix fun i previous ↦ (chooseColor i previous).choose
  have paintSeparates {j i : Index c} (h : j < i) (member : pick j ∈ forbidden (pick i)) :
      paint j ≠ paint i := by
    have step : paint i = (chooseColor i (fun k _ ↦ paint k)).choose :=
      wellFounded_lt.fix_eq _ i
    rw [step]
    exact (chooseColor i (fun k _ ↦ paint k)).choose_spec j h member
  let fiber (k : Index (ℵ₁ : Cardinal.{u})) : Set (Index c) := {i | paint i = k}
  have all : (⋃ k, fiber k) = Set.univ := by
    ext i
    exact ⟨fun _ ↦ mem_univ i, fun _ ↦ mem_iUnion.mpr ⟨paint i, rfl⟩⟩
  have chosen : ∃ k, #(fiber k) = c := by
    by_contra! fail
    have bounds (k : Index (ℵ₁ : Cardinal.{u})) : #(fiber k) < c := by
      have le := mk_le_mk_of_subset (subset_univ (fiber k))
      rw [mk_univ, size] at le
      exact lt_of_le_of_ne le (fail k)
    have indexBound : #(Index (ℵ₁ : Cardinal.{u})) < c := colorSize.trans_lt large
    have small := (card_iUnion_lt_iff_forall_of_isRegular regular indexBound).mpr bounds
    rw [all, mk_univ, size] at small
    exact (lt_irrefl c) small
  obtain ⟨k, hk⟩ := chosen
  refine ⟨pick '' fiber k, (mk_image_eq pickInj).trans hk, ?_⟩
  rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ different member
  have sameColor : paint i = paint j := (show paint i = k from hi).trans hj.symm
  rcases lt_trichotomy i j with lt | eq | gt
  · exact pickAvoids lt (mem_insert_of_mem _ member)
  · exact different (congrArg pick eq)
  · exact paintSeparates gt member sameColor.symm

/-- On a regular cardinal above `ℵ₁`, a rayless graph on countably infinite
columns has a full cardinality family of pairwise anticomplete columns and
an infinite independent subset in every one of the selected columns. -/
theorem reverse_product_regular {c : Cardinal.{u}} (regular : c.IsRegular) (large : ℵ₁ < c)
    (G : SimpleGraph (Index c × ℕ)) (rayless : Rayless G) :
    ∃ S : Set (Index c), #S = c ∧
      (∀ ⦃i j⦄, i ∈ S → j ∈ S → i ≠ j → ∀ m n, ¬ G.Adj (i, m) (j, n)) ∧
      ∃ A : Set (Index c × ℕ), GraphIndependent G A ∧
        ∀ i ∈ S, {n : ℕ | (i, n) ∈ A}.Infinite := by
  classical
  obtain ⟨_, path, _, ends, sub, _⟩ := exists_normal_rayless_comparability rayless
  let touched (i : Index c) : Set (Index c) :=
    (⋃ n : ℕ, Prod.fst '' {v | v ∈ path (i, n)}) \ {i}
  have small (i : Index c) : (touched i).Countable :=
    (countable_iUnion fun n : ℕ ↦ ((path (i, n)).finite_toSet.countable.image Prod.fst)).mono sdiff_subset
  obtain ⟨S, hS, free⟩ := countable_free_set regular large touched small
  have apart {i j : Index c} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (m n : ℕ) :
      ¬ G.Adj (i, m) (j, n) := by
    intro hadj
    have endpoint (x : Index c × ℕ) : x ∈ path x := by
      obtain ⟨l, eq⟩ := List.getLast?_eq_some_iff.mp (ends x).2
      rw [eq]
      simp
    rcases sub hadj with left | right
    · apply free hj hi ne.symm
      exact ⟨mem_iUnion.mpr ⟨n, ⟨(i, m), left.1.subset (endpoint (i, m)), rfl⟩⟩, ne⟩
    · apply free hi hj ne
      exact ⟨mem_iUnion.mpr ⟨m, ⟨(j, n), right.1.subset (endpoint (j, n)), rfl⟩⟩, ne.symm⟩
  let col (i : Index c) : Set (Index c × ℕ) := range (fun n : ℕ ↦ (i, n))
  have infCol (i : Index c) : (col i).Infinite :=
    infinite_range_of_injective (fun _ _ eq ↦ congrArg Prod.snd eq)
  choose B contained infinite independent using fun i ↦ infinite_independent_subset rayless (col i) (infCol i)
  let A : Set (Index c × ℕ) := ⋃ i : S, B i
  refine ⟨S, hS, fun {_ _} hi hj ne ↦ apart hi hj ne, A, ?_, ?_⟩
  · intro v w hv hw
    obtain ⟨i, vi⟩ := mem_iUnion.mp hv
    obtain ⟨j, wj⟩ := mem_iUnion.mp hw
    by_cases eq : (i : Index c) = j
    · exact independent i vi (eq.symm ▸ wj)
    · obtain ⟨m, rfl⟩ := contained i vi
      obtain ⟨n, rfl⟩ := contained j wj
      exact apart i.property j.property eq m n
  · intro i hi
    have hInf : (Prod.snd '' B i).Infinite := by
      apply (infinite i).image
      intro v hv w hw eq
      obtain ⟨m, rfl⟩ := contained i hv
      obtain ⟨n, rfl⟩ := contained i hw
      exact congrArg (fun k : ℕ ↦ (i, k)) eq
    apply hInf.mono
    rintro n ⟨v, hv, rfl⟩
    obtain ⟨m, rfl⟩ := contained i hv
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hv⟩

/-- The partition relation for the actual lexicographic order
`ω* · κ`, expressed by an order embedding with independent range. -/
theorem ordered_reverse_product_regular {c : Cardinal.{u}} (regular : c.IsRegular) (large : ℵ₁ < c)
    (G : SimpleGraph (Index c ×ₗ ℕᵒᵈ)) (rayless : Rayless G) :
    ∃ e : (Index c ×ₗ ℕᵒᵈ) ↪o (Index c ×ₗ ℕᵒᵈ), GraphIndependent G (range e) := by
  classical
  let ordered (x : Index c × ℕ) : Index c ×ₗ ℕᵒᵈ := toLex (x.1, OrderDual.toDual x.2)
  have orderedInj : Function.Injective ordered := by
    intro x y eq
    have flat := congrArg (fun z : Index c ×ₗ ℕᵒᵈ ↦
      ((ofLex z).1, OrderDual.ofDual (ofLex z).2)) eq
    exact flat
  have flatRayless : Rayless (G.comap ordered) := by
    rintro ⟨f, injective, path⟩
    exact rayless ⟨ordered ∘ f, orderedInj.comp injective, path⟩
  obtain ⟨S, hS, _, A, independent, hits⟩ :=
    reverse_product_regular regular large (G.comap ordered) flatRayless
  have fullType : typeLT S = c.ord := by
    apply le_antisymm
    · exact (type_mono (subset_univ S)).trans
        (OrderIso.Set.univ.ordinalType_congr.trans (type_toType _)).le
    · have le := ord_le_type ((· < ·) : S → S → Prop)
      rw [hS] at le
      exact le
  let columns : Index c ≃o S := OrderIso.ofRelIsoLT <|
    (Ordinal.type_eq.mp ((type_toType c.ord).trans fullType.symm)).some
  let row (i : Index c) : Set ℕ := {n | ((columns i).val, n) ∈ A}
  let inside (i : Index c) : ℕ ≃o row i := by
    let _ : Infinite (row i) := infinite_coe_iff.mpr (hits _ (columns i).property)
    exact Nat.Subtype.orderIsoOfNat (row i)
  let witness (x : Index c ×ₗ ℕᵒᵈ) : Index c × ℕ :=
    ((columns (ofLex x).1).val, (inside (ofLex x).1 (OrderDual.ofDual (ofLex x).2)).val)
  have increasing : StrictMono (ordered ∘ witness) := by
    intro x y lt
    rw [Prod.Lex.lt_iff] at lt
    change toLex ((witness x).1, OrderDual.toDual (witness x).2) <
      toLex ((witness y).1, OrderDual.toDual (witness y).2)
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt with different | ⟨eq, down⟩
    · exact Or.inl (columns.strictMono different)
    · refine Or.inr ⟨congrArg (fun i ↦ (columns i).val) eq, ?_⟩
      change (inside (ofLex y).1 (OrderDual.ofDual (ofLex y).2)).val <
        (inside (ofLex x).1 (OrderDual.ofDual (ofLex x).2)).val
      rw [eq]
      exact (inside (ofLex y).1).strictMono down
  refine ⟨OrderEmbedding.ofStrictMono (ordered ∘ witness) increasing, ?_⟩
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact independent (inside (ofLex x).1 _).property (inside (ofLex y).1 _).property

#print axioms countable_free_set
#print axioms reverse_product_regular
#print axioms ordered_reverse_product_regular

end

end Erdos601.WideColumns
