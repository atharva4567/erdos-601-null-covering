import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Deterministic extraction from random binary ladder uniformizers.
The measure-one hypothesis is separate for each ladder. -/

namespace Erdos601

open Set MeasureTheory Filter
open scoped Topology

theorem majority_uniformizes {Ω I D : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (one : I → Set Ω) (hmeas : ∀ i, MeasurableSet (one i))
    (ladder : D → ℕ → I) (color : D → ℕ → Bool)
    (h : ∀ d, μ (⋃ N : ℕ, {x | ∀ n ≥ N,
      x ∈ (if color d n = true then one (ladder d n) else (one (ladder d n))ᶜ)}) = 1) :
    ∃ u : I → Bool, ∀ d, ∃ N : ℕ, ∀ n ≥ N, u (ladder d n) = color d n := by
  classical
  refine ⟨fun i ↦ decide (1 / 2 < μ.real (one i)), ?_⟩
  intro d
  let good (n : ℕ) := if color d n = true then one (ladder d n) else (one (ladder d n))ᶜ
  let tail (N : ℕ) : Set Ω := {x | ∀ n ≥ N, x ∈ good n}
  have hmono : Monotone tail := fun _ _ hab _ hx n hn ↦ hx n (hab.trans hn)
  have hlim : Tendsto (μ ∘ tail) atTop (𝓝 1) := by
    have hu : μ (⋃ N, tail N) = 1 := h d
    simpa only [hu] using tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hreal : Tendsto (fun N ↦ μ.real (tail N)) atTop (𝓝 1) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.continuousAt_toReal (x := 1) (by simp)).tendsto.comp hlim
  obtain ⟨N, hN⟩ := (hreal.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgood : 1 / 2 < μ.real (good n) :=
    lt_of_lt_of_le hN (measureReal_mono (show tail N ⊆ good n from fun _ hx ↦ hx n hn))
  cases hc : color d n with
  | true =>
    simpa [good, hc] using hgood
  | false =>
    simp only [good, hc, Bool.false_eq_true, if_false] at hgood
    rw [probReal_compl_eq_one_sub (hmeas _)] at hgood
    simp only [decide_eq_false_iff_not]
    linarith

#print axioms majority_uniformizes

end Erdos601
