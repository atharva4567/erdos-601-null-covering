import Erdos601Adaptive

/-! Transfer at a nonmarker cut.  The graph construction supplies the
outgoing targets by repeating the available parent choices. -/
namespace Erdos601.CapTransfer
open Set Erdos601.Adaptive

variable {V K : Type*} [LinearOrder K]

/-- Below a nonmarker cut, one stage decides all the relevant lower targets.
For higher markers the retained cut itself is a lower bound on target height. -/
theorem finite_markers (height : V → K) (δ : K) (E : Finset K) (outside : δ ∉ E)
    (A : Set V) (early : ∀ v ∈ A, height v < δ)
    (a : ℕ → Set V) (settled : ∀ b < δ, ∃ n : ℕ, ∀ m ≥ n,
      ∀ v ∈ A, height v < b → v ∈ a m)
    (T : ℕ → K → V)
    (low : ∀ n β, β ∈ E → height (T n β) < β)
    (high : ∀ n β, β ∈ E → δ < β → δ ≤ height (T n β))
    (safe : ∀ n β, β ∈ E → T n β ∉ a n) :
    ∃ n, ∀ β ∈ E, T n β ∉ A := by
  classical
  have ex (b : K) : ∃ n : ℕ, ∀ m ≥ n, b < δ → ∀ v ∈ A, height v < b → v ∈ a m := by
    by_cases h : b < δ
    · obtain ⟨n,hn⟩ := settled b h
      exact ⟨n,fun m hm _ ↦ hn m hm⟩
    · exact ⟨0,fun _ _ e ↦ (h e).elim⟩
  choose f hf using ex
  refine ⟨E.sup f,?_⟩
  intro β hb hm
  rcases lt_trichotomy β δ with h | rfl | h
  · exact safe _ β hb (hf β _ (Finset.le_sup hb) h _ hm (low _ β hb))
  · exact outside hb
  · exact (early _ hm).not_ge (high _ β hb h)

/-- A copied profile has no incoming edge from earlier selections, and
the preceding finite-marker argument excludes outgoing edges to them. -/
theorem cap_survives (G : SimpleGraph V) (height : V → K) (δ : K)
    (E : Finset K) (outside : δ ∉ E)
    (A B R : Set V) (early : ∀ v ∈ A ∪ B, height v < δ)
    (a : ℕ → Set V) (settled : ∀ b < δ, ∃ n : ℕ, ∀ m ≥ n,
      ∀ v ∈ A, height v < b → v ∈ a m)
    (T : ℕ → K → V)
    (low : ∀ n β, β ∈ E → height (T n β) < β)
    (high : ∀ n β, β ∈ E → δ < β → δ ≤ height (T n β))
    (safe : ∀ n β, β ∈ E → T n β ∉ a n)
    (copy : ∀ n, ∃ x ∈ R, δ < height x ∧
      ∀ y, G.Adj x y → height y < height x → ∃ β ∈ E, T n β = y) :
    ∃ x ∈ R, x ∉ closed G A ∪ B := by
  obtain ⟨n,hn⟩ := finite_markers height δ E outside A
    (fun v hv ↦ early v (Or.inl hv)) a settled T low high safe
  obtain ⟨x,hx,ht,hc⟩ := copy n
  refine ⟨x,hx,?_⟩
  rintro (⟨y,hy,he⟩ | hb)
  · have hlt := (early y (Or.inl hy)).trans ht
    rcases he with he | he
    · exact hlt.ne (by rw [he])
    · obtain ⟨β,hβ,eq⟩ := hc y he.symm hlt
      exact hn β hβ (eq.symm ▸ hy)
  · exact (early x (Or.inr hb)).not_ge ht.le

end Erdos601.CapTransfer
#print axioms Erdos601.CapTransfer.finite_markers
#print axioms Erdos601.CapTransfer.cap_survives
