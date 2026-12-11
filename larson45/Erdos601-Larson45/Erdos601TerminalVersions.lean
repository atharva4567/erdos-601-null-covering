import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Disjoint

namespace Erdos601.TerminalVersions

/-- Given a branch through refining partitions and one alternative over each
branch condition, the alternatives are pairwise disjoint. The index `j` of an
alternative can be any later stage, including a limit. -/
theorem alternatives_pairwise_disjoint {ι B : Type*} [LinearOrder ι]
    [SemilatticeInf B] [OrderBot B] (next : ι → ι)
    (next_le_of_lt : ∀ ⦃i j⦄, i < j → next i ≤ j)
    (branch alternate : ι → B) (descending : Antitone branch)
    (below : ∀ i, alternate i ≤ branch i)
    (split : ∀ i, Disjoint (alternate i) (branch (next i))) :
    Pairwise (fun i j => Disjoint (alternate i) (alternate j)) := by
  intro i j different
  rcases lt_or_gt_of_ne different with earlier | later
  · exact (split i).mono_right ((below j).trans (descending (next_le_of_lt earlier)))
  · exact ((split j).mono_right ((below i).trans (descending (next_le_of_lt later)))).symm

/-- Independent slices of the alternative columns have independent union,
and each selected column differs from its corresponding active column. -/
theorem alternative_columns {ι B V : Type*} [LinearOrder ι] [SemilatticeInf B]
    [OrderBot B] (next : ι → ι)
    (next_le_of_lt : ∀ ⦃i j⦄, i < j → next i ≤ j)
    (branch alternate : ι → B) (descending : Antitone branch)
    (below : ∀ i, alternate i ≤ branch i)
    (split : ∀ i, Disjoint (alternate i) (branch (next i)))
    (nonzero : ∀ i, alternate i ≠ ⊥)
    (G : SimpleGraph (B × (ι × V)))
    (edge : ∀ ⦃x y⦄, G.Adj x y → ¬ Disjoint x.1 y.1)
    (slice : ι → Set V)
    (within : ∀ i ⦃v w⦄, v ∈ slice i → w ∈ slice i →
      ¬ G.Adj (alternate i, (next i, v)) (alternate i, (next i, w))) :
    (∀ i j ⦃v w⦄, v ∈ slice i → w ∈ slice j →
      ¬ G.Adj (alternate i, (next i, v)) (alternate j, (next j, w))) ∧
      ∀ i, alternate i ≠ branch (next i) := by
  have disjoint := alternatives_pairwise_disjoint next next_le_of_lt branch alternate
    descending below split
  constructor
  · intro i j v w hv hw
    by_cases same : i = j
    · subst j
      exact within i hv hw
    · exact fun adjacent => edge adjacent (disjoint same)
  · intro i equal
    have self : Disjoint (alternate i) (alternate i) := equal ▸ split i
    exact nonzero i (disjoint_self.mp self)

end Erdos601.TerminalVersions

#print axioms Erdos601.TerminalVersions.alternatives_pairwise_disjoint
#print axioms Erdos601.TerminalVersions.alternative_columns
