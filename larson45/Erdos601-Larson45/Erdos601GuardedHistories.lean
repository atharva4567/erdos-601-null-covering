import Erdos601Graph
import Mathlib.Data.Set.Finite.Basic

namespace Erdos601.GuardedHistories

open Set

variable {I : Type*} [LinearOrder I]

/-- The positions in a column that can still be selected after a history. -/
def residual (path : I × ℕ → List (I × ℕ)) (history : Set (I × ℕ)) (i : I) : Set ℕ :=
  {n | ∀ v ∈ history, v ≠ (i, n) ∧ ¬ (pathComparability path).Adj v (i, n)}

def Good (path : I × ℕ → List (I × ℕ)) (history : Set (I × ℕ)) : Prop :=
  ∀ bound : I, ∃ i > bound, (residual path history i).Infinite

variable {path : I × ℕ → List (I × ℕ)}

/-- If two histories and their guards are independent, their shared good part
cannot be exhausted by both histories. -/
theorem survives_one (earlier : ∀ ⦃v w⦄, PathAncestor path v w → v.1 < w.1)
    {A B C : Set (I × ℕ)}
    (independent : GraphIndependent (pathComparability path) (A ∪ B ∪ C))
    (bounded : ∃ b : I, ∀ v ∈ A ∪ B ∪ C, v.1 ≤ b)
    (shared : Good path ((A ∩ B) ∪ C)) :
    Good path (A ∪ C) ∨ Good path (B ∪ C) := by
  classical
  by_contra failure
  have hA : ¬ Good path (A ∪ C) := fun h => failure (Or.inl h)
  have hB : ¬ Good path (B ∪ C) := fun h => failure (Or.inr h)
  unfold Good at hA hB
  push Not at hA hB
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨bound, hbound⟩ := bounded
  obtain ⟨i, hi, large⟩ := shared (max bound (max a b))
  have aboveBound : bound < i := (le_max_left bound (max a b)).trans_lt hi
  have aboveFailures : max a b < i := (le_max_right bound (max a b)).trans_lt hi
  have hAfinite : (residual path (A ∪ C) i).Finite :=
    ha i ((le_max_left a b).trans_lt aboveFailures)
  have hBfinite : (residual path (B ∪ C) i).Finite :=
    hb i ((le_max_right a b).trans_lt aboveFailures)
  have blocker {S : Set (I × ℕ)} (sub : S ⊆ A ∪ B ∪ C) {n : ℕ}
      (miss : n ∉ residual path S i) : ∃ v ∈ S, PathAncestor path v (i, n) := by
    by_contra missingAncestor
    apply miss
    intro v hv
    have small := (hbound v (sub hv)).trans_lt aboveBound
    refine ⟨fun eq => (ne_of_lt small) (congrArg Prod.fst eq), ?_⟩
    rintro (down | up)
    · exact missingAncestor ⟨v, hv, down⟩
    · exact (not_lt_of_ge small.le) (earlier up)
  apply large
  apply (hAfinite.union hBfinite).subset
  intro n hn
  by_contra h
  have notA : n ∉ residual path (A ∪ C) i := fun hA => h (Or.inl hA)
  have notB : n ∉ residual path (B ∪ C) i := fun hB => h (Or.inr hB)
  obtain ⟨v, hv, vAnc⟩ := blocker (S := A ∪ C) ((union_subset_union_left C) subset_union_left) notA
  obtain ⟨w, hw, wAnc⟩ := blocker (S := B ∪ C) ((union_subset_union_left C) subset_union_right) notB
  have hvAll : v ∈ A ∪ B ∪ C := hv.elim (fun h => Or.inl (Or.inl h)) Or.inr
  have hwAll : w ∈ A ∪ B ∪ C := hw.elim (fun h => Or.inl (Or.inr h)) Or.inr
  rcases PathAncestor.predecessor_comparable vAnc wAnc with same | vBefore | wBefore
  · subst w
    have vShared : v ∈ (A ∩ B) ∪ C := hv.elim
      (fun inA => hw.elim (fun inB => Or.inl ⟨inA, inB⟩) Or.inr) Or.inr
    exact (hn v vShared).2 (Or.inl vAnc)
  · exact independent hvAll hwAll (Or.inl vBefore)
  · exact independent hvAll hwAll (Or.inr wBefore)

/-- A binary family survives every guard on a countable list if each guard
has a good shared history for distinct alternatives. -/
theorem survives_all (earlier : ∀ ⦃v w⦄, PathAncestor path v w → v.1 < w.1)
    (history : (ℕ → Bool) → Set (I × ℕ)) (guard : ℕ → Set (I × ℕ))
    (compatible : ∀ n r s, r ≠ s →
      GraphIndependent (pathComparability path) (history r ∪ history s ∪ guard n))
    (bounded : ∀ n r s, r ≠ s → ∃ b : I, ∀ v ∈ history r ∪ history s ∪ guard n, v.1 ≤ b)
    (shared : ∀ n r s, r ≠ s → Good path ((history r ∩ history s) ∪ guard n)) :
    ∃ r, ∀ n, Good path (history r ∪ guard n) := by
  classical
  let bad (n : ℕ) : ℕ → Bool :=
    if h : ∃ r, ¬ Good path (history r ∪ guard n) then h.choose else fun _ => false
  let r : ℕ → Bool := fun n => Bool.not (bad n n)
  refine ⟨r, fun n => ?_⟩
  by_contra fail
  have hasBad : ∃ s, ¬ Good path (history s ∪ guard n) := ⟨r, fail⟩
  have badFails : ¬ Good path (history (bad n) ∪ guard n) := by
    simp only [bad, dif_pos hasBad]
    exact hasBad.choose_spec
  have different : r ≠ bad n := by
    intro eq
    have hn := congrFun eq n
    change Bool.not (bad n n) = bad n n at hn
    have flips : ∀ b : Bool, Bool.not b ≠ b := by
      intro b
      cases b <;> decide
    exact flips _ hn
  exact (survives_one earlier (compatible n r (bad n) different)
    (bounded n r (bad n) different) (shared n r (bad n) different)).elim fail badFails

#print axioms survives_one
#print axioms survives_all

end Erdos601.GuardedHistories
