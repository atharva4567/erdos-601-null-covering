import Erdos601NullCovering
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Order.Hom.Lex

namespace Erdos601.CoverBlocks

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

variable {J V : Type u} [LinearOrder J] [WellFoundedLT J]
  [LinearOrder V] [WellFoundedLT V]

private def sectionAt (S : Set (J ×ₗ V)) (j : J) : Set V :=
  {x | toLex (j, x) ∈ S}

/-- A subset of a lexicographic sum has full order type when every section does. -/
private theorem type_le_of_sections (S : Set (J ×ₗ V))
    (full : ∀ j, typeLT V ≤ inheritedType (sectionAt S j)) :
    typeLT (J ×ₗ V) ≤ inheritedType S := by
  classical
  have each (j : J) : Nonempty (((· < ·) : V → V → Prop) ↪r
      ((· < ·) : sectionAt S j → sectionAt S j → Prop)) :=
    Ordinal.type_le_iff'.mp (full j)
  let e (j : J) := (each j).some
  let f (a : J ×ₗ V) : S :=
    ⟨toLex ((ofLex a).1, (e (ofLex a).1 (ofLex a).2).val),
      (e (ofLex a).1 (ofLex a).2).property⟩
  refine (RelEmbedding.ofMonotone f ?_).ordinal_type_le
  intro a b hab
  rcases Prod.Lex.lt_iff.mp hab with h | ⟨h, h'⟩
  · exact Prod.Lex.lt_iff.mpr (Or.inl h)
  · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨h, ?_⟩)
    change (e (ofLex a).1 (ofLex a).2).val < (e (ofLex b).1 (ofLex b).2).val
    rw [h]
    exact (e (ofLex b).1).map_rel_iff.mpr h'

/-- A cofinite cover of a lexicographic sum by smaller sets restricts to
a cofinite cover by smaller sets of its common summand, provided that
the number of summands is below the regular cardinal of the index set. -/
theorem smaller_cover_of_lex_sum {I : Type u} (regular : Cardinal.IsRegular #I)
    (blocks : #J < #I)
    (S : I → Set (J ×ₗ V)) (small : ∀ i, inheritedType (S i) < typeLT (J ×ₗ V))
    (cover : ∀ x : J ×ₗ V, {i | x ∉ S i}.Finite) :
    ∃ T : I → Set V, (∀ i, inheritedType (T i) < typeLT V) ∧
      ∀ x : V, {i | x ∉ T i}.Finite := by
  classical
  have fails (i : I) : ∃ j, inheritedType (sectionAt (S i) j) < typeLT V := by
    by_contra! h
    exact (not_lt_of_ge (type_le_of_sections _ h)) (small i)
  choose bad hBad using fails
  have blocks' : #J < (#I).ord.cof := by rwa [regular.cof_ord]
  obtain ⟨j, hj⟩ := Cardinal.infinite_pigeonhole bad regular.1 blocks'
  let reindex : I ≃ (bad ⁻¹' {j}) := (Cardinal.eq.mp hj.symm).some
  let index : I ↪ I := reindex.toEmbedding.trans (Function.Embedding.subtype _)
  have fixed (i : I) : bad (index i) = j := (reindex i).property
  refine ⟨fun i => sectionAt (S (index i)) j, ?_, ?_⟩
  · intro i
    simpa only [fixed] using hBad (index i)
  · intro x
    exact (cover (toLex (j, x))).preimage_embedding index

end Erdos601.CoverBlocks

#print axioms Erdos601.CoverBlocks.smaller_cover_of_lex_sum
