import Erdos601Graph
import Mathlib.Order.OrderIsoNat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Forests using all Cohen coordinates. The enumeration order is
distinct from the inherited ordinal order of the threshold. -/
namespace Erdos601.CohenOverlap
open Set

variable {V : Type*}

/-- A path cannot repeatedly change its direction in a functional forest. -/
theorem forest_rayless {K : Type*} [LinearOrder K] [WellFoundedLT K]
    (G : SimpleGraph V) (par : V → V → Prop) (idx : V → K) (n : V → ℕ)
    (edge : ∀ x y, G.Adj x y → par x y ∨ par y x)
    (unique : ∀ x y z, par x y → par x z → y = z)
    (dec : ∀ x y, par x y → idx y < idx x)
    (inc : ∀ x y, par x y → n x < n y) : Rayless G := by
  rintro ⟨f,hf,h⟩
  by_cases up : ∀ i, par (f i) (f (i+1))
  · apply not_strictAnti_of_wellFoundedLT (fun i ↦ idx (f i))
    exact strictAnti_nat_of_succ_lt (fun i ↦ dec _ _ (up i))
  push Not at up
  obtain ⟨i,hi⟩ := up
  have down (k : ℕ) : par (f (i+k+1)) (f (i+k)) := by
    induction k with
    | zero => exact (edge _ _ (h i)).resolve_left hi
    | succ k ih =>
      apply (edge _ _ (h (i+k+1))).resolve_left
      intro bad
      have := hf (unique _ _ _ ih bad)
      omega
  apply not_strictAnti_of_wellFoundedLT (fun k ↦ n (f (i+k)))
  exact strictAnti_nat_of_succ_lt (fun k ↦ inc _ _ (down k))

theorem roots_independent (G : SimpleGraph V) (par : V → V → Prop)
    (edge : ∀ x y, G.Adj x y → par x y ∨ par y x) :
    GraphIndependent G {x | ∀ y, ¬par x y} := by
  intro x y hx hy e
  exact (edge x y e).elim (hx y) (hy x)

/-- On any still unset coordinate the integer sum can realize every
prescribed code. The other inputs are held fixed. -/
theorem prescribe_sum {I : Type*} [DecidableEq I] (s : Finset I) (i : I)
    (hi : i ∈ s) (a : I → ℤ) (v : ℤ) :
    ∃ b : I → ℤ, (∀ j, j ≠ i → b j = a j) ∧ ∑ j ∈ s, b j = v := by
  let b := Function.update a i (v - ∑ j ∈ s.erase i, a j)
  have he (j : I) (h : j ≠ i) : b j = a j := Function.update_of_ne h _ _
  refine ⟨b,he,?_⟩
  have eq : ∑ j ∈ s.erase i, b j = ∑ j ∈ s.erase i, a j :=
    Finset.sum_congr rfl (fun j hj ↦ he j (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase s b hi,eq]
  simp [b]

/-- Over one missing integer real, arbitrary offsets from the other
coordinates do not obstruct high ranks with prescribed sum. -/
theorem high_rank (p : ℕ → Option ℤ) (fin : {n | p n ≠ none}.Finite)
    (off : ℕ → ℤ) (N : ℕ) (v : ℤ) :
    ∃ n > N, ∃ q : ℕ → Option ℤ, {k | q k ≠ none}.Finite ∧
      (∀ k z, p k = some z → q k = some z) ∧ q n = some (v - off n) := by
  obtain ⟨m,hm⟩ := fin.bddAbove
  let n := max N m + 1
  have hn : N < n := Nat.lt_succ_of_le (le_max_left ..)
  have pn : p n = none := by
    by_contra h
    exact (Nat.lt_succ_of_le (le_max_right N m)).not_ge (hm (show n ∈ {i | p i ≠ none} from h))
  let q := Function.update p n (some (v - off n))
  refine ⟨n,hn,q,(fin.insert n).subset ?_,?_,by simp [q]⟩
  · intro k hk
    by_cases h : k = n
    · exact Or.inl h
    · exact Or.inr (show p k ≠ none by simpa [q,h] using hk)
  · intro k z h
    have ne : k ≠ n := by rintro rfl; simp [pn] at h
    simpa [q,ne] using h

/-- Two disjoint infinite sets forced into an old supergraph yield a ray.
The edges need only be individually possible before the supergraph test. -/
theorem biclique_ray (G : SimpleGraph V) (A B : Set V) (ha : A.Infinite) (hb : B.Infinite)
    (hd : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : ¬Rayless G := by
  let f := ha.natEmbedding A
  let g := hb.natEmbedding B
  let r (n : ℕ) : V := if n % 2 = 0 then (f (n/2)).val else (g (n/2)).val
  intro h
  apply h
  refine ⟨r,?_,?_⟩
  · intro n m eq
    unfold r at eq
    split at eq <;> split at eq
    · have := f.injective (Subtype.ext eq)
      omega
    · exact (disjoint_left.mp hd (f _).property (eq.symm ▸ (g (m/2)).property)).elim
    · exact (disjoint_left.mp hd (f _).property (eq ▸ (g (n/2)).property)).elim
    · have := g.injective (Subtype.ext eq)
      omega
  · intro n
    unfold r
    split <;> split
    · omega
    · exact cross _ (f _).property _ (g _).property
    · exact (cross _ (f _).property _ (g _).property).symm
    · omega

end Erdos601.CohenOverlap
#print axioms Erdos601.CohenOverlap.forest_rayless
#print axioms Erdos601.CohenOverlap.roots_independent
#print axioms Erdos601.CohenOverlap.prescribe_sum
#print axioms Erdos601.CohenOverlap.high_rank
#print axioms Erdos601.CohenOverlap.biclique_ray
