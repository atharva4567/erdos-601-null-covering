import Erdos601NullCovering
import Mathlib.SetTheory.Cardinal.Regular

/-! Common tail protection for finite set mappings. -/

namespace Erdos601.Stretch

open Set Ordinal
universe u v

def tailResidual {V : Type u} [LE V] (f : V → Finset V) (D : Set V) (b : V) : Set V :=
  {x | b ≤ x ∧ ∀ y ∈ f x, y ∉ D}

/-- A forbidden bounded cofinite cover of each tail yields one protection
set for all tail requirements. `smallPast` is closure under unions indexed
by an initial segment of the cover labels. -/
theorem tail_avoidance_of_no_cover {I : Type v} {V : Type u}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder V] [WellFoundedLT V]
    (f : V → Finset V) (small : Set V → Prop) (target : Ordinal.{u})
    (smallPast : ∀ (i : I) (D : Iio i → Set V),
      (∀ j, small (D j)) → small (⋃ j, D j))
    (commonBound : ∀ b : I → V, ∃ t : V, ∀ i, b i ≤ t)
    (noCover : ∀ (t : V) (S : I → Set V),
      (∀ i, S i ⊆ Ici t) → (∀ i, inheritedType (S i) < target) →
      ¬ ∀ x ∈ Ici t, {i | x ∉ S i}.Finite) :
    ∃ K : Set V, small K ∧ ∀ D : Set V, small D → Disjoint D K →
      ∀ b : V, target ≤ inheritedType (tailResidual f D b) := by
  classical
  by_contra failure
  let SmallSet := {D : Set V // small D}
  have bad (K : SmallSet) :
      ∃ d : SmallSet × V, Disjoint d.1.val K.val ∧
        inheritedType (tailResidual f d.1.val d.2) < target := by
    by_contra none
    apply failure
    refine ⟨K.val, K.property, ?_⟩
    intro D hD disj b
    exact le_of_not_gt (fun h ↦ none ⟨(⟨D, hD⟩, b), disj, h⟩)
  let past (i : I) (previous : ∀ j : I, j < i → SmallSet × V) : SmallSet :=
    ⟨⋃ j : Iio i, (previous j.val j.property).1.val,
      smallPast i _ (fun j ↦ (previous j.val j.property).1.property)⟩
  let next (i : I) (previous : ∀ j : I, j < i → SmallSet × V) : SmallSet × V :=
    (bad (past i previous)).choose
  let wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  let choice := wf.fix (C := fun _ ↦ SmallSet × V) next
  have step (i : I) :
      Disjoint (choice i).1.val (⋃ j : Iio i, (choice j.val).1.val) ∧
        inheritedType (tailResidual f (choice i).1.val (choice i).2) < target := by
    have equation : choice i = next i (fun j _ ↦ choice j) := wf.fix_eq next i
    rw [equation]
    exact (bad (past i (fun j _ ↦ choice j))).choose_spec
  let D (i : I) : Set V := (choice i).1.val
  have laterDisjoint {i j : I} (h : i < j) : Disjoint (D j) (D i) :=
    (step j).1.mono_right (fun x hx ↦ mem_iUnion.mpr ⟨⟨i, h⟩, hx⟩)
  have disjoint : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := by
    intro i j different
    rcases lt_or_gt_of_ne different with h | h
    · exact (laterDisjoint h).symm
    · exact laterDisjoint h
  obtain ⟨t, ht⟩ := commonBound (fun i ↦ (choice i).2)
  let S (i : I) := tailResidual f (D i) t
  apply noCover t S (fun _ _ hx ↦ hx.1) ?_ ?_
  · intro i
    exact (Ordinal.type_mono (show S i ⊆ tailResidual f (D i) (choice i).2 from
      fun _ hx ↦ ⟨(ht i).trans hx.1, hx.2⟩)).trans_lt (step i).2
  · intro x hx
    have fibres (y : V) : {i | y ∈ D i}.Finite := by
      refine Set.Subsingleton.finite ?_
      intro i hi j hj
      by_contra different
      exact (Set.disjoint_left.mp (disjoint different)) hi hj
    apply ((f x).finite_toSet.biUnion fun y _ ↦ fibres y).subset
    intro i absent
    have contact : ¬ ∀ y ∈ f x, y ∉ D i := fun h ↦ absent ⟨hx, h⟩
    push Not at contact
    obtain ⟨y, hy, hyD⟩ := contact
    exact mem_iUnion₂.mpr ⟨y, hy, hyD⟩

/-- Cardinal instantiation of common tail protection. The strict label
bound supplies one cutoff in the source and bounds the previous exclusions. -/
theorem tail_avoidance_regular {I V : Type u}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder V] [WellFoundedLT V]
    (f : V → Finset V) (card : Cardinal.{u}) (regular : card.IsRegular)
    (labelCard : Cardinal.mk I < card) (sourceCof : card ≤ Order.cof V)
    (target : Ordinal.{u})
    (noCover : ∀ (t : V) (S : I → Set V),
      (∀ i, S i ⊆ Ici t) → (∀ i, inheritedType (S i) < target) →
      ¬ ∀ x ∈ Ici t, {i | x ∉ S i}.Finite) :
    ∃ K : Set V, Cardinal.mk K < card ∧
      ∀ D : Set V, Cardinal.mk D < card → Disjoint D K →
      ∀ b : V, target ≤ inheritedType (tailResidual f D b) := by
  apply tail_avoidance_of_no_cover f (fun D ↦ Cardinal.mk D < card) target ?_ ?_ noCover
  · intro i D hD
    have initialCard : Cardinal.mk (Iio i) < card := by
      simpa using (Cardinal.mk_le_mk_of_subset (subset_univ (Iio i))).trans_lt
        (show Cardinal.mk (univ : Set I) < card from by simpa using labelCard)
    exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regular initialCard).2 hD
  · intro b
    have notCofinal : ¬ IsCofinal (range b) := fun h ↦
      ((sourceCof.trans (Order.cof_le h)).trans Cardinal.mk_range_le).not_gt labelCard
    obtain ⟨t, ht⟩ := not_isCofinal_iff.mp notCofinal
    exact ⟨t, fun i ↦ (ht _ (mem_range_self i)).le⟩

end Erdos601.Stretch

#print axioms Erdos601.Stretch.tail_avoidance_of_no_cover
#print axioms Erdos601.Stretch.tail_avoidance_regular
