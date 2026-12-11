import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Basic

namespace Erdos601.ColumnSplitting

open Set

/-- A single partition into countably many colors meets every countable
list of infinite subset tests infinitely often in each color. -/
theorem split_countable_tests {V : Type*} (tests : ℕ → Set V)
    (infinite : ∀ i, (tests i).Infinite) :
    ∃ color : V → ℕ, ∀ i c, {x | x ∈ tests i ∧ color x = c}.Infinite := by
  classical
  choose fresh fresh_mem fresh_unused using
    fun n (old : Finset V) => (infinite (Nat.unpair n).1).exists_notMem_finset old
  let used : ℕ → Finset V := Nat.rec ∅ fun n old => insert (fresh n old) old
  let chosen : ℕ → V := fun n => fresh n (used n)
  have used_succ (n : ℕ) : used (n + 1) = insert (chosen n) (used n) := rfl
  have increasing : Monotone used := monotone_nat_of_le_succ fun n => by
    rw [used_succ]
    exact Finset.subset_insert _ _
  have different {i j : ℕ} (h : i < j) : chosen i ≠ chosen j := by
    intro eq
    have earlier : chosen i ∈ used (i + 1) := by simp [used_succ]
    have later : chosen i ∈ used j := (increasing (Nat.succ_le_of_lt h)) earlier
    rw [eq] at later
    exact fresh_unused j (used j) later
  have injective : Function.Injective chosen := by
    intro i j equal
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (different lt equal).elim
    · exact eq
    · exact (different gt equal.symm).elim
  let code : ℕ → ℕ := fun n => (Nat.unpair (Nat.unpair n).2).1
  let color : V → ℕ := fun x => if h : ∃ n, chosen n = x then code h.choose else 0
  have color_chosen (n : ℕ) : color (chosen n) = code n := by
    have hit : ∃ k, chosen k = chosen n := ⟨n, rfl⟩
    simp only [color, dif_pos hit, injective hit.choose_spec]
  refine ⟨color, fun i c => ?_⟩
  let atTest : ℕ → V := fun k => chosen (Nat.pair i (Nat.pair c k))
  have atTest_injective : Function.Injective atTest := by
    intro k l equal
    exact (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp (injective equal)).2).2
  refine (Set.infinite_range_of_injective atTest_injective).mono ?_
  rintro x ⟨k, rfl⟩
  constructor
  · simpa [atTest, chosen] using fresh_mem (Nat.pair i (Nat.pair c k))
      (used (Nat.pair i (Nat.pair c k)))
  · simp [atTest, color_chosen, code]

end Erdos601.ColumnSplitting

#print axioms Erdos601.ColumnSplitting.split_countable_tests
