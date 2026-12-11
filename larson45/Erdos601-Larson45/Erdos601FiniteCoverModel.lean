import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-! Finite coherent predecessor sets for a tower with cofinite projection
domains. The existence of the coherent injections and the ordinal
realization are given in the mathematical notes. -/
namespace Erdos601.FiniteCoverModel
open Set
variable {I : Type*} [LinearOrder I]

def approx (e : I → I → ℕ) (a : I) (n : ℕ) : Set I :=
  {i | i < a ∧ e a i ≤ n}

def predecessors (e : I → I → ℕ) (a : I) (n : ℕ) : Set I :=
  {i ∈ approx e a n | approx e i n = approx e a n ∩ Iio i}

theorem finite_approx (e : I → I → ℕ) (inj : ∀ a, (Iio a).InjOn (e a))
    (a : I) (n : ℕ) : (approx e a n).Finite := by
  apply Set.Finite.of_finite_image (f := e a) ?_ ((inj a).mono (fun _ h ↦ h.1))
  apply (finite_Iic n).subset
  rintro _ ⟨i,hi,rfl⟩
  exact hi.2

theorem finite_predecessors (e : I → I → ℕ) (inj : ∀ a, (Iio a).InjOn (e a))
    (a : I) (n : ℕ) : (predecessors e a n).Finite :=
  (finite_approx e inj a n).subset (fun _ h ↦ h.1)

theorem predecessor_prefix (e : I → I → ℕ) {a b : I} {n : ℕ}
    (h : a ∈ predecessors e b n) :
    predecessors e a n = predecessors e b n ∩ Iio a := by
  have hEq := h.2
  ext i
  change (i ∈ approx e a n ∧ approx e i n = approx e a n ∩ Iio i) ↔
    (i ∈ approx e b n ∧ approx e i n = approx e b n ∩ Iio i) ∧ i < a
  rw [hEq]
  constructor
  · rintro ⟨⟨hi,ia⟩,eq⟩
    have small : Iio i ⊆ Iio a := Iio_subset_Iio ia.le
    exact ⟨⟨hi,by rwa [inter_assoc, inter_eq_right.mpr small] at eq⟩,ia⟩
  · rintro ⟨⟨hi,eq⟩,ia⟩
    have small : Iio i ⊆ Iio a := Iio_subset_Iio ia.le
    exact ⟨⟨hi,ia⟩,by rwa [inter_assoc, inter_eq_right.mpr small]⟩

theorem eventually_predecessor (e : I → I → ℕ)
    (coh : ∀ a b, a < b → {i | i < a ∧ e a i ≠ e b i}.Finite)
    {a b : I} (lt : a < b) :
    ∃ N : ℕ, ∀ n ≥ N, a ∈ predecessors e b n := by
  let E : Set I := {i | i < a ∧ e a i ≠ e b i}
  have s := ((coh a b lt).image (e a)).union ((coh a b lt).image (e b))
  obtain ⟨N,hN⟩ := (s.insert (e b a)).bddAbove
  refine ⟨N,fun n le ↦ ⟨⟨lt,(hN (Or.inl rfl)).trans le⟩,?_⟩⟩
  ext i
  change (i < a ∧ e a i ≤ n) ↔ (i < b ∧ e b i ≤ n) ∧ i < a
  by_cases he : e a i = e b i
  · rw [he]
    exact ⟨fun ⟨ia,h⟩ ↦ ⟨⟨ia.trans lt,h⟩,ia⟩, fun h ↦ ⟨h.2,h.1.2⟩⟩
  · have ha (ia : i < a) : e a i ≤ n :=
      (hN (Or.inr (Or.inl ⟨i,show i ∈ E from ⟨ia,he⟩,rfl⟩))).trans le
    have hb (ia : i < a) : e b i ≤ n :=
      (hN (Or.inr (Or.inr ⟨i,show i ∈ E from ⟨ia,he⟩,rfl⟩))).trans le
    exact ⟨fun h ↦ ⟨⟨h.1.trans lt,hb h.1⟩,h.1⟩,fun h ↦ ⟨h.2,ha h.2⟩⟩

end Erdos601.FiniteCoverModel
#print axioms Erdos601.FiniteCoverModel.finite_predecessors
#print axioms Erdos601.FiniteCoverModel.predecessor_prefix
#print axioms Erdos601.FiniteCoverModel.eventually_predecessor
