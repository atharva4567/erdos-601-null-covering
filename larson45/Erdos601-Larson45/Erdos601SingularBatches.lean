import Erdos601NullCovering
import Erdos601Graph
import Mathlib.SetTheory.Cardinal.Regular

namespace Erdos601.SingularBatches

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

variable {V : Type u}

/-- The comparison neighborhood removed by selecting one slice. -/
def removed (p : V → List V) (S : Set V) : Set V :=
  {z | ∃ x ∈ S, x = z ∨ PathAncestor p x z ∨ PathAncestor p z x}

private def desc (p : V → List V) (S : Set V) : Set V :=
  {z | ∃ x ∈ S, x = z ∨ PathAncestor p x z}

private def anc (p : V → List V) (S : Set V) : Set V :=
  ⋃ x : S, {z | z ∈ p x.val}

private theorem removed_subset (p : V → List V) (last : ∀ v, (p v).getLast? = some v)
    (S : Set V) : removed p S ⊆ desc p S ∪ anc p S := by
  rintro z ⟨x, hx, rfl | below | above⟩
  · exact Or.inl ⟨x, hx, Or.inl rfl⟩
  · exact Or.inl ⟨x, hx, Or.inr below⟩
  · exact Or.inr (mem_iUnion.mpr ⟨⟨x, hx⟩, above.1.subset (List.mem_of_getLast? (last z))⟩)

private theorem disjoint_desc {I : Type u} (p : V → List V) (S : I → Set V)
    (slices : Pairwise fun i j => Disjoint (S i) (S j))
    (anti : GraphIndependent (pathComparability p) (⋃ i, S i)) :
    Pairwise fun i j => Disjoint (desc p (S i)) (desc p (S j)) := by
  intro i j different
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
  have distinct : x ≠ y := fun eq => Set.disjoint_left.mp (slices different) (eq ▸ hx) hy
  have noEdge := anti (mem_iUnion.mpr ⟨i, hx⟩) (mem_iUnion.mpr ⟨j, hy⟩)
  rcases ex with rfl | below
  · rcases ey with eq | above
    · exact distinct eq.symm
    · exact noEdge (Or.inr above)
  · rcases ey with rfl | above
    · exact noEdge (Or.inl below)
    · rcases PathAncestor.predecessor_comparable below above with eq | xy | yx
      · exact distinct eq
      · exact noEdge (Or.inl xy)
      · exact noEdge (Or.inr yx)

private theorem card_anc_le (p : V → List V) (S : Set V) {c : Cardinal.{u}}
    (infinite : ℵ₀ ≤ c) (bound : #S ≤ c) : #(anc p S) ≤ c := by
  have small (x : S) : #({z | z ∈ p x.val} : Set V) ≤ ℵ₀ :=
    Cardinal.le_aleph0_iff_set_countable.mpr (List.finite_toSet (p x.val)).countable
  calc
    #(anc p S) ≤ #S * ⨆ x : S, #({z | z ∈ p x.val} : Set V) := Cardinal.mk_iUnion_le _
    _ ≤ c * c := mul_le_mul' bound (ciSup_le' fun x => (small x).trans infinite)
    _ = c := Cardinal.mul_eq_self infinite

variable [LinearOrder V] [WellFoundedLT V]

/-- From a partition of one antichain into slices, one slice can be used
without lowering any of fewer full power-type reservoirs. The bound on
the slice cardinalities handles strict ancestors as well as descendants. -/
theorem choose_slice_preserving_powers {I J : Type u} {κ : Cardinal.{u}}
    (many : ℵ₀ ≤ #I) (below : #I < κ) (few : #J < #I)
    (p : V → List V) (last : ∀ v, (p v).getLast? = some v) (S : I → Set V)
    (slices : Pairwise fun i j => Disjoint (S i) (S j))
    (anti : GraphIndependent (pathComparability p) (⋃ i, S i))
    (size : ∀ i, #(S i) ≤ #I) (R : J → Set V) (exponent : J → Ordinal.{u})
    (full : ∀ j, inheritedType (R j) = ω ^ exponent j)
    (cardinal : ∀ j, (ω ^ exponent j).card = κ) :
    ∃ i, ∀ j, inheritedType (R j \ removed p (S i)) = ω ^ exponent j := by
  classical
  let D i := desc p (S i)
  have dis := disjoint_desc p S slices anti
  have existsGood : ∃ i, ∀ j, inheritedType (R j \ D i) = ω ^ exponent j := by
    by_contra! fail
    choose f hf using fail
    have injective : Function.Injective f := by
      intro i k eq
      by_contra ne
      have hend : (R (f i) \ D i) ∪ (R (f i) \ D k) = R (f i) := by
        ext z
        have nonboth : z ∈ D i → z ∈ D k → False := fun hi hk =>
          Set.disjoint_left.mp (dis ne) hi hk
        simp only [mem_union, mem_sdiff]
        tauto
      have hfull := omega_power_union (exponent (f i)) _ _ (hend.symm ▸ full (f i))
      exact hfull.elim (hf i) (by simpa only [eq] using hf k)
    exact few.not_ge (Cardinal.mk_le_of_injective injective)
  obtain ⟨i, good⟩ := existsGood
  refine ⟨i, fun j => ?_⟩
  let A := anc p (S i)
  let U := R j \ D i
  have hs : #((U ∩ A : Set V)) < κ :=
    (Cardinal.mk_le_mk_of_subset inter_subset_right).trans_lt
      ((card_anc_le p (S i) many (size i)).trans_lt below)
  have ht : inheritedType (U ∩ A) ≠ ω ^ exponent j := by
    intro eq
    have h := congrArg Ordinal.card eq
    rw [inheritedType, Ordinal.card_type, cardinal] at h
    exact hs.ne h
  have union_eq : (U \ A) ∪ (U ∩ A) = U := by
    ext z
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    tauto
  have fullUnion : inheritedType ((U \ A) ∪ (U ∩ A)) = ω ^ exponent j := by
    rw [union_eq]
    exact good j
  have leftFull := (omega_power_union (exponent j) _ _ fullUnion).resolve_right ht
  refine le_antisymm ((Ordinal.type_mono (sdiff_subset : R j \ removed p (S i) ⊆ R j)).trans
    (full j).le) ?_
  rw [← leftFull]
  apply Ordinal.type_mono
  rintro z ⟨⟨hz, hzD⟩, hzA⟩
  exact ⟨hz, fun removedZ => (removed_subset p last (S i) removedZ).elim hzD hzA⟩

end Erdos601.SingularBatches

#print axioms Erdos601.SingularBatches.choose_slice_preserving_powers
