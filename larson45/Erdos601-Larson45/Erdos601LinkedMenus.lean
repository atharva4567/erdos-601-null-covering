import Mathlib.Data.Set.Countable
import Mathlib.Order.Bounds.Basic

/-! Counting decoded traces in linked menus modulo bounded sets. -/

namespace Erdos601.LinkedMenus

open Set

/-- Countably many linked menus can accept only countably many traces when
distinct trace carriers intersect in a bounded set. Acceptance permits a
bounded error in the witness. -/
theorem countable_decoded_traces {I S : Type*} [LinearOrder I]
    (carrier : S → Set I) (menu : ℕ → Set (Set I))
    (separate : ∀ ⦃s t⦄, s ≠ t → BddAbove (carrier s ∩ carrier t))
    (linked : ∀ k ⦃A B : Set I⦄, A ∈ menu k → B ∈ menu k → ¬ BddAbove (A ∩ B)) :
    {s | ∃ k A, A ∈ menu k ∧ BddAbove (A \ carrier s)}.Countable := by
  classical
  let traces (k : ℕ) : Set S := {s | ∃ A ∈ menu k, BddAbove (A \ carrier s)}
  have few (k : ℕ) : (traces k).Subsingleton := by
    intro s hs t ht
    obtain ⟨A, hA, hErrorA⟩ := hs
    obtain ⟨B, hB, hErrorB⟩ := ht
    by_contra different
    apply linked k hA hB
    apply (((separate different).union hErrorA).union hErrorB).mono
    intro i hi
    by_cases hs : i ∈ carrier s
    · by_cases ht : i ∈ carrier t
      · exact Or.inl (Or.inl ⟨hs, ht⟩)
      · exact Or.inr ⟨hi.2, ht⟩
    · exact Or.inl (Or.inr ⟨hi.1, hs⟩)
  refine (countable_iUnion (fun k ↦ (few k).countable)).mono ?_
  intro s hs
  obtain ⟨k, A, hA, hError⟩ := hs
  exact mem_iUnion.mpr ⟨k, A, hA, hError⟩

end Erdos601.LinkedMenus

#print axioms Erdos601.LinkedMenus.countable_decoded_traces
