import Mathlib.Data.Set.Lattice
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
Combinatorial cores of the local-to-global capped-cover theorem and of the
first-exit selector analysis. Order types, Milner–Rado covers, row tests and
Baire category are not formalized; only the set-theoretic bookkeeping is.
-/

namespace Erdos601.Selectors

open Cardinal

universe u

/-- A cofinite cover of `A`: every point of `A` is omitted by finitely many labels. -/
def CofiniteCover {X L : Type*} (S : L → Set X) (A : Set X) : Prop :=
  ∀ x ∈ A, Set.Finite {j | x ∉ S j}

/-- **Restriction.** Tracing a cofinite cover on a subset gives a cofinite cover of it. -/
theorem CofiniteCover.restrict {X L : Type*} {S : L → Set X} {A B : Set X}
    (h : CofiniteCover S A) (hBA : B ⊆ A) :
    CofiniteCover (fun j => S j ∩ B) B := by
  intro x hx
  refine (h x (hBA hx)).subset ?_
  intro j hj hS
  exact hj ⟨hS, hx⟩

/-- **Concatenation.** Identically labelled covers of blocks unite to a cover of the union. -/
theorem CofiniteCover.blockwise {X L ι : Type*} (B : ι → Set X) (S : ι → L → Set X)
    (h : ∀ i, CofiniteCover (S i) (B i)) :
    CofiniteCover (fun j => ⋃ i, S i j) (⋃ i, B i) := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine (h i x hi).subset ?_
  intro j hj hS
  exact hj (Set.mem_iUnion.mpr ⟨i, hS⟩)

/-- **Subfamilies.** Reindexing along an injection keeps a cofinite cover. -/
theorem CofiniteCover.reindex {X L L' : Type*} {S : L → Set X} {A : Set X}
    (h : CofiniteCover S A) (e : L' → L) (he : Function.Injective e) :
    CofiniteCover (S ∘ e) A := by
  intro x hx
  exact (h x hx).preimage (fun a _ b _ hab => he hab)

/-- **Counting core of the lower-bound lemma.** If every point lies in some
member of a family of sets each of cardinality at most `μ`, the whole type has
cardinality at most `#ι * μ`. With `ι = ω₁` and `μ < κ` this is the step that
forces some `A_j` to be large at a singular `κ` of cofinality `ω₁`. -/
theorem card_le_of_cover {U ι : Type u} (A : ι → Set U) (hcov : ∀ x, ∃ j, x ∈ A j)
    (μ : Cardinal.{u}) (hA : ∀ j, #(A j) ≤ μ) : #U ≤ #ι * μ := by
  have hsub : (Set.univ : Set U) ⊆ ⋃ j, A j := by
    intro x _
    obtain ⟨j, hj⟩ := hcov x
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  calc #U = #(Set.univ : Set U) := mk_univ.symm
    _ ≤ #(⋃ j, A j) := mk_le_mk_of_subset hsub
    _ ≤ #ι * ⨆ j, #(A j) := mk_iUnion_le _
    _ ≤ #ι * μ := by
        gcongr
        exact ciSup_le' hA

/-- Rank-passing pattern that defeats the selectors `s 0, …, s m` from column `m` on. -/
def avoid (s : ℕ → ℕ → ℕ) (m : ℕ) : Set (ℕ × ℕ) :=
  {p | m ≤ p.1 ∧ ∀ i ≤ m, p.2 ≠ s i p.1}

/-- The patterns decrease with the rank, like the sets of fibers passing `H_{ρ,m}`. -/
theorem avoid_antitone (s : ℕ → ℕ → ℕ) : Antitone (avoid s) := by
  intro m m' hmm' p hp
  exact ⟨le_trans hmm' hp.1, fun i hi => hp.2 i (le_trans hi hmm')⟩

/-- Every pattern has nonempty columns arbitrarily far out (the density requirement). -/
theorem avoid_columns (s : ℕ → ℕ → ℕ) (m N : ℕ) :
    ∃ t ≥ N, ∃ k, (t, k) ∈ avoid s m := by
  refine ⟨max N m, le_max_left _ _,
    (Finset.range (m + 1)).sup (fun i => s i (max N m)) + 1, le_max_right _ _, ?_⟩
  intro i hi heq
  have hle : s i (max N m) ≤ (Finset.range (m + 1)).sup (fun i => s i (max N m)) :=
    Finset.le_sup (f := fun i => s i (max N m)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have heq' : (Finset.range (m + 1)).sup (fun i => s i (max N m)) + 1 = s i (max N m) := heq
  omega

/-- **Abstract realizability.** Selector `i` misses the whole pattern of rank `i`. -/
theorem selector_avoids (s : ℕ → ℕ → ℕ) (i t : ℕ) : (t, s i t) ∉ avoid s i := by
  intro hp
  exact hp.2 i le_rfl rfl

/-- **Density.** If a pattern has nonempty columns beyond every bound, every
finite assignment extends to a selector meeting it. -/
theorem extend_meets (Q : Set (ℕ × ℕ)) (hQ : ∀ N, ∃ t ≥ N, ∃ k, (t, k) ∈ Q)
    (N : ℕ) (f : ℕ → ℕ) :
    ∃ s : ℕ → ℕ, (∀ t < N, s t = f t) ∧ ∃ t, (t, s t) ∈ Q := by
  obtain ⟨t, ht, k, hk⟩ := hQ N
  refine ⟨Function.update f t k, ?_, t, ?_⟩
  · intro t' ht'
    have hne : t' ≠ t := by omega
    exact Function.update_of_ne hne k f
  · simpa using hk

end Erdos601.Selectors

#print axioms Erdos601.Selectors.CofiniteCover.restrict
#print axioms Erdos601.Selectors.CofiniteCover.blockwise
#print axioms Erdos601.Selectors.CofiniteCover.reindex
#print axioms Erdos601.Selectors.card_le_of_cover
#print axioms Erdos601.Selectors.avoid_antitone
#print axioms Erdos601.Selectors.avoid_columns
#print axioms Erdos601.Selectors.selector_avoids
#print axioms Erdos601.Selectors.extend_meets
