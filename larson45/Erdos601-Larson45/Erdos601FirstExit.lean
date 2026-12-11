import Mathlib.Order.Antichain
import Mathlib.Data.Set.Lattice

/-!
First-exit decompositions relative to a downward-closed set of vertices.

Everything is stated for an arbitrary partial order whose closed ancestors of a
vertex are pairwise comparable (the forest hypothesis), an arbitrary height
function that strictly increases along the order, and an arbitrary family of
"small" sets. The fiber of a vertex outside `K` is represented by the set of
its ancestors in `K`; when `K` is downward closed this set is a finite initial
chain whose maximum is the last ancestor in `K`, and the empty set plays the
role of a virtual root. No ordinal arithmetic and no claim about Erdos 601 is
formalized here.
-/

namespace Erdos601.FirstExit

open Set

universe u

variable {Y : Type u} [PartialOrder Y]

/-- Ancestors of `x` lying in `K` (closed: `x` itself counts if it is in `K`). -/
def kanc (K : Set Y) (x : Y) : Set Y := {a | a ∈ K ∧ a ≤ x}

/-- Vertices with no closed ancestor in `D`. -/
def residual (D : Set Y) : Set Y := {y | ∀ a ∈ D, ¬ a ≤ y}

/-- Closed descendant cone. -/
def cone (D : Set Y) : Set Y := {y | ∃ a ∈ D, a ≤ y}

variable (forest : ∀ y a b : Y, a ≤ y → b ≤ y → a ≤ b ∨ b ≤ a)
include forest

/-- **First-exit invariance.** Above a vertex outside a downward-closed set,
the set of ancestors in that set does not change. -/
theorem kanc_eq_of_le {K : Set Y} (down : ∀ k ∈ K, ∀ a ≤ k, a ∈ K)
    {x y : Y} (hx : x ∉ K) (hxy : x ≤ y) : kanc K y = kanc K x := by
  ext a
  constructor
  · rintro ⟨haK, hay⟩
    refine ⟨haK, ?_⟩
    rcases forest y a x hay hxy with h | h
    · exact h
    · exact absurd (down a haK x h) hx
  · rintro ⟨haK, hax⟩
    exact ⟨haK, le_trans hax hxy⟩

/-- **Distinct first-exit fibers are anticomplete.** -/
theorem fibers_anticomplete {K : Set Y} (down : ∀ k ∈ K, ∀ a ≤ k, a ∈ K)
    {x y : Y} (hx : x ∉ K) (hy : y ∉ K) (hne : kanc K x ≠ kanc K y) :
    ¬ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · intro h
    exact hne (kanc_eq_of_le forest down hx h).symm
  · intro h
    exact hne (kanc_eq_of_le forest down hy h)

/-- **Independent selection inside fibers.** A set outside `K` is an antichain
as soon as it is an antichain inside every first-exit fiber. -/
theorem antichain_of_fiberwise {K : Set Y} (down : ∀ k ∈ K, ∀ a ≤ k, a ∈ K)
    {S : Set Y} (hS : S ⊆ Kᶜ)
    (fib : ∀ x ∈ S, ∀ y ∈ S, kanc K x = kanc K y → x ≤ y → x = y) :
    IsAntichain (· ≤ ·) S := by
  intro x hx y hy hne hxy
  by_cases h : kanc K x = kanc K y
  · exact hne (fib x hx y hy h hxy)
  · exact (fibers_anticomplete forest down (hS hx) (hS hy) h).1 hxy

omit forest in
/-- **Depth sublevels are residuals of levels.** If `K` is downward closed
and every vertex has ancestors at all lower heights, a vertex has no ancestor
in the height-`m` level of `K` exactly when all its ancestors in `K` have
height below `m`. Thus a first-exit fiber whose node has height `h` lies in
the residual of level `h+1`, and the virtual-root fiber lies in the residual
of level `0`. -/
theorem residual_level_iff {K : Set Y} (down : ∀ k ∈ K, ∀ a ≤ k, a ∈ K)
    (ht : Y → ℕ) (reach : ∀ y (n : ℕ), n ≤ ht y → ∃ a, a ≤ y ∧ ht a = n)
    (m : ℕ) (x : Y) :
    x ∈ residual {a | a ∈ K ∧ ht a = m} ↔ ∀ a ∈ kanc K x, ht a < m := by
  constructor
  · intro hx a ⟨haK, hax⟩
    by_contra hge
    obtain ⟨b, hba, hbm⟩ := reach a m (not_lt.mp hge)
    exact hx b ⟨down a haK b hba, hbm⟩ (le_trans hba hax)
  · intro h a ⟨haK, ham⟩ hax
    exact absurd (h a ⟨haK, hax⟩) (by omega)

/-- **Full-cone vertices lie in every destructive subset of their level.**
If a vertex has a cone that is not small, every subset of its level with
small residual contains it. -/
theorem fullcone_mem (ht : Y → ℕ) (htMono : ∀ y z, y < z → ht y < ht z)
    (Small : Set Y → Prop) (mono : ∀ {A B : Set Y}, A ⊆ B → Small B → Small A)
    {E : Set Y} (m : ℕ) (hE : ∀ e ∈ E, ht e = m) (hres : Small (residual E))
    {a : Y} (ha : ht a = m) (hfull : ¬ Small (cone {a})) : a ∈ E := by
  by_contra haE
  apply hfull
  refine mono ?_ hres
  rintro y ⟨a', ha', hay⟩ e he hey
  rw [Set.mem_singleton_iff] at ha'
  subst ha'
  rcases forest y e a' hey hay with h | h
  · rcases eq_or_lt_of_le h with h | h
    · exact haE (h ▸ he)
    · have := htMono e a' h
      have := hE e he
      omega
  · rcases eq_or_lt_of_le h with h | h
    · exact haE (h ▸ he)
    · have := htMono a' e h
      have := hE e he
      omega

/-- **Stacking.** Two disjoint subsets of one level cannot both have small
residual unless everything is small. Hence disjoint witness trees cannot
share a level; successive layers must sit above earlier ones. -/
theorem no_disjoint_destructive (ht : Y → ℕ) (htMono : ∀ y z, y < z → ht y < ht z)
    (Small : Set Y → Prop) (union : ∀ {A B : Set Y}, Small A → Small B → Small (A ∪ B))
    (mono : ∀ {A B : Set Y}, A ⊆ B → Small B → Small A)
    {E E' : Set Y} (m : ℕ) (hE : ∀ e ∈ E, ht e = m) (hE' : ∀ e ∈ E', ht e = m)
    (disj : Disjoint E E') (h1 : Small (residual E)) (h2 : Small (residual E')) :
    Small (Set.univ : Set Y) := by
  refine mono ?_ (union h1 h2)
  intro y _
  by_contra hy
  have h1' : y ∉ residual E := fun h => hy (Or.inl h)
  have h2' : y ∉ residual E' := fun h => hy (Or.inr h)
  have hA : ∃ e ∈ E, e ≤ y := by
    by_contra hc
    exact h1' fun e he hey => hc ⟨e, he, hey⟩
  have hB : ∃ e ∈ E', e ≤ y := by
    by_contra hc
    exact h2' fun e he hey => hc ⟨e, he, hey⟩
  obtain ⟨e, he, hey⟩ := hA
  obtain ⟨e', he', hey'⟩ := hB
  have heq : e = e' := by
    rcases forest y e e' hey hey' with h | h
    · rcases eq_or_lt_of_le h with h | h
      · exact h
      · have := htMono e e' h
        have := hE e he
        have := hE' e' he'
        omega
    · rcases eq_or_lt_of_le h with h | h
      · exact h.symm
      · have := htMono e' e h
        have := hE e he
        have := hE' e' he'
        omega
  exact Set.disjoint_left.mp disj he (heq ▸ he')

end Erdos601.FirstExit

namespace Erdos601.FirstExit

open Set

/-- **Exact selection criterion, abstract form.** For tests that are monotone
and countably prime, a countable union passes every test exactly when every
test is passed by some member. Applied in each row to the row-rank tests, this
is the first-exit selection criterion. -/
theorem union_passes_iff {Y ι : Type*} (H : ℕ → Set Y → Prop)
    (mono : ∀ m, ∀ {A B : Set Y}, A ⊆ B → H m A → H m B)
    (prime : ∀ m, ∀ A : ι → Set Y, H m (⋃ i, A i) → ∃ i, H m (A i))
    (A : ι → Set Y) :
    (∀ m, H m (⋃ i, A i)) ↔ ∀ m, ∃ i, H m (A i) := by
  constructor
  · intro h m
    exact prime m A (h m)
  · rintro h m
    obtain ⟨i, hi⟩ := h m
    exact mono m (Set.subset_iUnion A i) hi

end Erdos601.FirstExit

#print axioms Erdos601.FirstExit.kanc_eq_of_le
#print axioms Erdos601.FirstExit.fibers_anticomplete
#print axioms Erdos601.FirstExit.antichain_of_fiberwise
#print axioms Erdos601.FirstExit.residual_level_iff
#print axioms Erdos601.FirstExit.fullcone_mem
#print axioms Erdos601.FirstExit.no_disjoint_destructive
#print axioms Erdos601.FirstExit.union_passes_iff
