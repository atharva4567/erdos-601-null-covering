import Erdos601NullCovering
import Mathlib.Data.Set.Finite.Lattice

namespace Erdos601.CofiniteCover

open Set Ordinal

universe u v

/-- Every infinite indexed subfamily covers the underlying order exactly when
each vertex belongs to all but finitely many members. -/
theorem all_infinite_cover_iff {I : Type v} {V : Type u} (S : I → Set V) :
    (∀ a : Set I, a.Infinite → ∀ x : V, ∃ i ∈ a, x ∈ S i) ↔
      ∀ x : V, {i | x ∉ S i}.Finite := by
  classical
  constructor
  · intro covers x
    by_contra missing
    obtain ⟨i, absent, present⟩ := covers {i | x ∉ S i} missing x
    exact absent present
  · intro finite a infinite x
    by_contra noWitness
    apply infinite
    apply (finite x).subset
    intro i member present
    exact noWitness ⟨i, member, present⟩

/-- Finitely many contacts cannot hit infinitely many disjoint exclusion
sets. If each resulting residual has smaller order type, the residuals
are the ordinal cover used in the first-failure criterion. -/
theorem residuals_form_cover {I : Type v} {V : Type u}
    [LinearOrder V] [WellFoundedLT V] (f : V → Finset V) (D : I → Set V)
    (disjoint : Pairwise (fun i j => Disjoint (D i) (D j)))
    (small : ∀ i, Erdos601.inheritedType {x | ∀ y ∈ f x, y ∉ D i} < typeLT V) :
    ∃ S : I → Set V, (∀ i, Erdos601.inheritedType (S i) < typeLT V) ∧
      ∀ a : Set I, a.Infinite → ∀ x : V, ∃ i ∈ a, x ∈ S i := by
  classical
  let S : I → Set V := fun i => {x | ∀ y ∈ f x, y ∉ D i}
  refine ⟨S, small, (all_infinite_cover_iff S).2 ?_⟩
  intro x
  have fibres : ∀ y : V, {i | y ∈ D i}.Finite := by
    intro y
    refine Set.Subsingleton.finite ?_
    intro i hi j hj
    by_contra different
    exact (Set.disjoint_left.mp (disjoint different)) hi hj
  apply ((f x).finite_toSet.biUnion fun y _ => fibres y).subset
  intro i absent
  simp only [mem_ofPred_eq, S, not_forall, Classical.not_not] at absent
  obtain ⟨y, hy, contact⟩ := absent
  exact Set.mem_iUnion₂.mpr ⟨y, hy, contact⟩

/-- Countable contact sets give only countably many omissions across
pairwise disjoint exclusions. The contacts may have a separate codomain. -/
theorem residuals_have_countable_omissions {I : Type v} {V W : Type*}
    (f : V → Set W) (countable : ∀ x, (f x).Countable) (D : I → Set W)
    (disjoint : Pairwise (fun i j => Disjoint (D i) (D j))) :
    ∀ x, {i | ¬ Disjoint (f x) (D i)}.Countable := by
  classical
  intro x
  have fibre (y : W) : {i | y ∈ D i}.Countable := by
    apply Set.Subsingleton.countable
    intro i hi j hj
    by_contra ne
    exact Set.disjoint_left.mp (disjoint ne) hi hj
  apply ((countable x).biUnion fun y _ => fibre y).mono
  intro i missing
  have contact : ∃ y, y ∈ f x ∧ y ∈ D i := by
    by_contra! noContact
    exact missing (Set.disjoint_left.mpr noContact)
  obtain ⟨y, hy, hi⟩ := contact
  exact mem_iUnion₂.mpr ⟨y, hy, hi⟩

/-- A cover can replace all indices in a prescribed subfamily by distinct
indices of a second cover. This applies independently in each ordinal block. -/
theorem cover_with_replacements {I J V : Type*} (replace : Set I)
    [DecidablePred (· ∈ replace)]
    (index : replace ↪ J) (original : I → Set V) (backup : J → Set V)
    (hOriginal : ∀ x : V, {i | x ∉ original i}.Finite)
    (hBackup : ∀ x : V, {j | x ∉ backup j}.Finite) :
    ∀ x : V, {i | x ∉ (if h : i ∈ replace then backup (index ⟨i, h⟩) else original i)}.Finite := by
  classical
  intro x
  have extra : (Subtype.val '' (index ⁻¹' {j | x ∉ backup j})).Finite :=
    ((hBackup x).preimage_embedding index).image Subtype.val
  refine ((hOriginal x).union extra).subset ?_
  intro i missing
  by_cases h : i ∈ replace
  · right
    refine ⟨⟨i, h⟩, ?_, rfl⟩
    change x ∉ backup (index ⟨i, h⟩)
    simpa only [mem_ofPred_eq, dif_pos h] using missing
  · left
    simpa only [mem_ofPred_eq, dif_neg h] using missing

/-- The same-index Cartesian product of two cofinite covers has the
cofinite covering property in the product. -/
theorem cover_product {I V W : Type*} (S : I → Set V) (T : I → Set W)
    (hS : ∀ x : V, {i | x ∉ S i}.Finite) (hT : ∀ y : W, {i | y ∉ T i}.Finite) :
    ∀ p : V × W, {i | p ∉ S i ×ˢ T i}.Finite := by
  intro p
  refine ((hS p.1).union (hT p.2)).subset ?_
  intro i missing
  simpa only [mem_ofPred_eq, mem_prod, not_and_or, mem_union] using missing

/-- Fill every member of a group of covers with the common covering set
for that group. A point misses only finitely many groups, then only finitely
many members within each of those groups. -/
theorem cover_grouped {J V : Type*} {I : J → Type*} (common : J → Set V)
    (individual : (j : J) → I j → Set V)
    (hCommon : ∀ x : V, {j | x ∉ common j}.Finite)
    (hIndividual : ∀ j (x : V), {i | x ∉ individual j i}.Finite) :
    ∀ x : V, {p : Sigma I | x ∉ common p.1 ∪ individual p.1 p.2}.Finite := by
  intro x
  have finiteUnion := (hCommon x).biUnion fun j _ =>
    (hIndividual j x).image (Sigma.mk j)
  refine finiteUnion.subset ?_
  intro p absent
  have both : x ∉ common p.1 ∧ x ∉ individual p.1 p.2 := by
    simpa only [mem_ofPred_eq, mem_union, not_or] using absent
  exact mem_iUnion₂.mpr ⟨p.1, both.1, p.2, both.2, by cases p; rfl⟩

end Erdos601.CofiniteCover

#print axioms Erdos601.CofiniteCover.all_infinite_cover_iff
#print axioms Erdos601.CofiniteCover.residuals_form_cover
#print axioms Erdos601.CofiniteCover.residuals_have_countable_omissions
#print axioms Erdos601.CofiniteCover.cover_with_replacements
#print axioms Erdos601.CofiniteCover.cover_product
#print axioms Erdos601.CofiniteCover.cover_grouped
