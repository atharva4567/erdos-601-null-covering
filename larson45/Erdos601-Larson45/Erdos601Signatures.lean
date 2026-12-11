import Mathlib.Order.Antichain
import Mathlib.Data.List.Infix
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Ordinal.Rank

/-!
Ancestor signatures, rank-height staircases, and destructive subfamilies.

These are the order-theoretic cores of the weighted-signature section of the
notes. Every statement is about an arbitrary partial order; the forest
hypothesis is only the comparability of the ancestors of a vertex, and
"small" is an arbitrary family closed under subsets and binary unions. No
ordinal arithmetic, no endpoint hypothesis, and no claim about Erdos 601 is
formalized here.
-/

namespace Erdos601.Signatures

open Set

universe u v

variable {Y : Type u} [PartialOrder Y]

/-- If strict comparability is sent to a strict prefix, the inverse image of a
prefix-free family of signatures is an antichain. -/
theorem prefixFree_preimage_antichain {L : Type v} (σ : Y → List L)
    (strict : ∀ y z : Y, y < z → σ y <+: σ z ∧ σ y ≠ σ z)
    (P : Set (List L)) (free : ∀ s ∈ P, ∀ t ∈ P, s <+: t → s = t) :
    IsAntichain (· ≤ ·) (σ ⁻¹' P) := by
  intro a ha b hb hne hle
  obtain ⟨hpre, hneq⟩ := strict a b (lt_of_le_of_ne hle hne)
  exact hneq (free _ ha _ hb hpre)

/-- Upward well-foundedness (no infinite ascending chain, i.e. raylessness of a
forest) gives a rank that strictly decreases along the order. -/
theorem rayless_rank (hwf : WellFounded (fun a b : Y => b < a)) :
    ∃ ρ : Y → Ordinal.{u}, ∀ y z : Y, y < z → ρ z < ρ y := by
  refine ⟨fun y => (hwf.apply y).rank, ?_⟩
  intro y z hyz
  exact Acc.rank_lt_of_rel (hwf.apply y) hyz

/-- Rank-height staircases. Height strictly increases and rank strictly
decreases along the order; a set of (height, rank) pairs in which a larger
height never carries a smaller rank pulls back to an antichain. -/
theorem staircase_antichain {O : Type v} [LinearOrder O] (ht : Y → ℕ) (ρ : Y → O)
    (htMono : ∀ y z, y < z → ht y < ht z) (ρAnti : ∀ y z, y < z → ρ z < ρ y)
    (A : Set (ℕ × O)) (stair : ∀ p ∈ A, ∀ q ∈ A, p.1 < q.1 → p.2 ≤ q.2) :
    IsAntichain (· ≤ ·) {y | (ht y, ρ y) ∈ A} := by
  intro a ha b hb hne hle
  have hlt : a < b := lt_of_le_of_ne hle hne
  exact absurd (stair _ ha _ hb (htMono a b hlt)) (not_le.mpr (ρAnti a b hlt))

/-- Closed descendant cone of a set of vertices. -/
def cone (D : Set Y) : Set Y := {y | ∃ a ∈ D, a ≤ y}

/-- Vertices with no closed ancestor in `D`. -/
def residual (D : Set Y) : Set Y := {y | ∀ a ∈ D, ¬ a ≤ y}

/-- Finite incidence: a vertex lies in the cones of at most as many members of
a disjoint family as it has closed ancestors. -/
theorem incidence_card_le {ι : Type u} (D : ι → Set Y)
    (disj : Pairwise fun i j => Disjoint (D i) (D j)) (y : Y) :
    Cardinal.mk {i // ∃ a ∈ D i, a ≤ y} ≤ Cardinal.mk {a // a ≤ y} := by
  classical
  let f : {i // ∃ a ∈ D i, a ≤ y} → {a // a ≤ y} :=
    fun i => ⟨i.2.choose, i.2.choose_spec.2⟩
  refine Cardinal.mk_le_of_injective (f := f) ?_
  intro i j hij
  have hval : i.2.choose = j.2.choose := congrArg Subtype.val hij
  by_contra hne
  have hij' : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
  have hi := i.2.choose_spec.1
  have hj := j.2.choose_spec.1
  rw [hval] at hi
  exact Set.disjoint_left.mp (disj hij') hi hj

/-- Cones of distinct members of an antichain are mutually incomparable. -/
theorem cones_incomparable (forest : ∀ y a b : Y, a ≤ y → b ≤ y → a ≤ b ∨ b ≤ a)
    {D : Set Y} (anti : IsAntichain (· ≤ ·) D) {a b y z : Y}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (hay : a ≤ y) (hbz : b ≤ z) :
    ¬ y ≤ z := by
  intro hyz
  rcases forest z a b (le_trans hay hyz) hbz with h | h
  · exact anti ha hb hab h
  · exact anti hb ha (Ne.symm hab) h

/-- Inside an antichain, the residual of a subfamily is the residual of the
whole antichain together with the cone of the complementary subfamily. -/
theorem residual_subset_eq (forest : ∀ y a b : Y, a ≤ y → b ≤ y → a ≤ b ∨ b ≤ a)
    {D E : Set Y} (anti : IsAntichain (· ≤ ·) D) (hE : E ⊆ D) :
    residual E = residual D ∪ cone (D \ E) := by
  ext y
  constructor
  · intro hy
    by_cases h : ∃ a ∈ D, a ≤ y
    · obtain ⟨a, haD, hay⟩ := h
      exact Or.inr ⟨a, ⟨haD, fun haE => hy a haE hay⟩, hay⟩
    · exact Or.inl fun a ha hay => h ⟨a, ha, hay⟩
  · rintro (hy | ⟨a, ⟨haD, haE⟩, hay⟩)
    · intro b hb hby
      exact hy b (hE hb) hby
    · intro b hb hby
      have hbD := hE hb
      rcases forest y a b hay hby with hab | hba
      · by_cases h : a = b
        · exact haE (by rw [h]; exact hb)
        · exact anti haD hbD h hab
      · by_cases h : b = a
        · exact haE (by rw [← h]; exact hb)
        · exact anti hbD haD h hba

/-- A subfamily of a destructive antichain is destructive exactly when the cone
of the complementary subfamily is small. -/
theorem subset_destructive_iff (Small : Set Y → Prop)
    (mono : ∀ {A B : Set Y}, A ⊆ B → Small B → Small A)
    (union : ∀ {A B : Set Y}, Small A → Small B → Small (A ∪ B))
    (forest : ∀ y a b : Y, a ≤ y → b ≤ y → a ≤ b ∨ b ≤ a)
    {D E : Set Y} (anti : IsAntichain (· ≤ ·) D) (hE : E ⊆ D)
    (hD : Small (residual D)) :
    Small (residual E) ↔ Small (cone (D \ E)) := by
  rw [residual_subset_eq forest anti hE]
  exact ⟨fun h => mono Set.subset_union_right h, fun h => union hD h⟩

/-- Every height level is destructive once the lower levels are small: its
residual consists of lower vertices only. -/
theorem level_residual_subset (ht : Y → ℕ) (n : ℕ)
    (reach : ∀ y, n ≤ ht y → ∃ a, a ≤ y ∧ ht a = n) :
    residual {a | ht a = n} ⊆ {y | ht y < n} := by
  intro y hy
  by_contra h
  obtain ⟨a, hay, han⟩ := reach y (not_lt.mp h)
  exact hy a han hay

/-- Order-type form of the full-union theorem. Nothing about the size of the
members is assumed: if every small set leaves a complement containing a
nonempty set that is destructive relative to that complement, then no family
that meets every nonempty destructive set has small union. -/
theorem maximal_family_union_not_small (Small : Set Y → Prop)
    (mono : ∀ {A B : Set Y}, A ⊆ B → Small B → Small A)
    (union : ∀ {A B : Set Y}, Small A → Small B → Small (A ∪ B))
    (hered : ∀ U : Set Y, Small U →
      ∃ D ⊆ Uᶜ, D.Nonempty ∧ Small {y | y ∈ Uᶜ ∧ ∀ a ∈ D, ¬ a ≤ y})
    (M : Set (Set Y))
    (maximal : ∀ D : Set Y, Small (residual D) → D.Nonempty →
      ∃ E ∈ M, (D ∩ E).Nonempty) :
    ¬ Small (⋃₀ M) := by
  intro hU
  obtain ⟨D, hDU, hDne, hres⟩ := hered _ hU
  have hsub : residual D ⊆ ⋃₀ M ∪ {y | y ∈ (⋃₀ M)ᶜ ∧ ∀ a ∈ D, ¬ a ≤ y} := by
    intro y hy
    by_cases hyU : y ∈ ⋃₀ M
    · exact Or.inl hyU
    · exact Or.inr ⟨hyU, hy⟩
  obtain ⟨E, hEM, x, hxD, hxE⟩ := maximal D (mono hsub (union hU hres)) hDne
  exact hDU hxD ⟨E, hEM, hxE⟩

end Erdos601.Signatures

#print axioms Erdos601.Signatures.prefixFree_preimage_antichain
#print axioms Erdos601.Signatures.rayless_rank
#print axioms Erdos601.Signatures.staircase_antichain
#print axioms Erdos601.Signatures.incidence_card_le
#print axioms Erdos601.Signatures.subset_destructive_iff
#print axioms Erdos601.Signatures.level_residual_subset
#print axioms Erdos601.Signatures.maximal_family_union_not_small
