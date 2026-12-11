import Mathlib.Order.Antichain
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-!
Coherent ancestor projections, minimal-element realization, raylessness descent,
and the cardinal core of cap extraction.

The order-theoretic part works in an arbitrary partial order whose closed
ancestors of each vertex are pairwise comparable (the forest hypothesis).
"Small" is an arbitrary family closed under subsets and binary unions. The
cardinal part concerns arbitrary indexed families of ordinals and of sets.
Nothing about Erdos 601 itself, no ordinal sum, and no endpoint hypothesis is
formalized here.
-/

namespace Erdos601.Projections

open Set Cardinal

universe u v

section Forest

variable {Y : Type u} [PartialOrder Y]

/-- Closed descendant cone of a set of vertices. -/
def cone (D : Set Y) : Set Y := {y | ∃ a ∈ D, a ≤ y}

/-- Vertices with no closed ancestor in `D`. -/
def residual (D : Set Y) : Set Y := {y | ∀ a ∈ D, ¬ a ≤ y}

/-- Pull back a subfamily `A` of `D` along an ancestor map `p` defined on `E`. -/
def pull (E : Set Y) (p : Y → Y) (A : Set Y) : Set Y := {e | e ∈ E ∧ p e ∈ A}

omit [PartialOrder Y] in
/-- Pullback respects differences, so the projection identity gives
injectivity of the induced map of quotient algebras. -/
theorem pull_diff (E : Set Y) (p : Y → Y) (A B : Set Y) :
    pull E p (A \ B) = pull E p A \ pull E p B := by
  ext e
  simp only [pull, Set.mem_sdiff]
  constructor
  · rintro ⟨he, ha, hb⟩
    exact ⟨⟨he, ha⟩, fun h => hb h.2⟩
  · rintro ⟨⟨he, ha⟩, hb⟩
    exact ⟨he, ha, fun h => hb ⟨he, h⟩⟩

variable (forest : ∀ y a b : Y, a ≤ y → b ≤ y → a ≤ b ∨ b ≤ a)
include forest

/-- A vertex has at most one closed ancestor in an antichain. -/
theorem ancestor_unique {D : Set Y} (anti : IsAntichain (· ≤ ·) D)
    {a b y : Y} (ha : a ∈ D) (hb : b ∈ D) (hay : a ≤ y) (hby : b ≤ y) : a = b := by
  by_contra hne
  rcases forest y a b hay hby with h | h
  · exact anti ha hb hne h
  · exact anti hb ha (Ne.symm hne) h

/-- Ancestor maps compose: the `D`-ancestor of a vertex of `F` is the
`D`-ancestor of its `E`-ancestor. -/
theorem projection_compose {D E F : Set Y} (anti : IsAntichain (· ≤ ·) D)
    (p q r : Y → Y)
    (hp : ∀ e ∈ E, p e ∈ D ∧ p e ≤ e) (hq : ∀ f ∈ F, q f ∈ E ∧ q f ≤ f)
    (hr : ∀ f ∈ F, r f ∈ D ∧ r f ≤ f) :
    ∀ f ∈ F, r f = p (q f) := by
  intro f hf
  obtain ⟨hqE, hqf⟩ := hq f hf
  obtain ⟨hpD, hpq⟩ := hp (q f) hqE
  obtain ⟨hrD, hrf⟩ := hr f hf
  exact ancestor_unique forest anti hrD hpD hrf (le_trans hpq hqf)

/-- The two cones differ only inside the residual of the refining family. -/
theorem cone_pull_sandwich {D E : Set Y} (anti : IsAntichain (· ≤ ·) D)
    (p : Y → Y) (hp : ∀ e ∈ E, p e ∈ D ∧ p e ≤ e) {A : Set Y} (hA : A ⊆ D) :
    cone (pull E p A) ⊆ cone A ∧ cone A ⊆ cone (pull E p A) ∪ residual E := by
  constructor
  · rintro y ⟨e, ⟨heE, hpA⟩, hey⟩
    exact ⟨p e, hpA, le_trans (hp e heE).2 hey⟩
  · rintro y ⟨a, haA, hay⟩
    by_cases h : y ∈ residual E
    · exact Or.inr h
    · left
      have h' : ∃ e ∈ E, e ≤ y := by
        by_contra hc
        exact h fun e he hey => hc ⟨e, he, hey⟩
      obtain ⟨e, heE, hey⟩ := h'
      obtain ⟨hpD, hpe⟩ := hp e heE
      have : p e = a := ancestor_unique forest anti hpD (hA haA) (le_trans hpe hey) hay
      exact ⟨e, ⟨heE, this ▸ haA⟩, hey⟩

/-- **Projection identity.** If `E` refines the antichain `D` and is itself
destructive, a subfamily of `D` has small cone exactly when its pullback
to `E` has small cone. For consecutive height levels of a forest whose levels
are small, `E` is any higher level. -/
theorem projection_identity (Small : Set Y → Prop)
    (mono : ∀ {A B : Set Y}, A ⊆ B → Small B → Small A)
    (union : ∀ {A B : Set Y}, Small A → Small B → Small (A ∪ B))
    {D E : Set Y} (anti : IsAntichain (· ≤ ·) D)
    (p : Y → Y) (hp : ∀ e ∈ E, p e ∈ D ∧ p e ≤ e) (hE : Small (residual E))
    {A : Set Y} (hA : A ⊆ D) :
    Small (cone A) ↔ Small (cone (pull E p A)) := by
  obtain ⟨h1, h2⟩ := cone_pull_sandwich forest anti p hp hA
  exact ⟨fun h => mono h1 h, fun h => mono h2 (union h hE)⟩

/-- The pullback of a destructive subfamily is destructive. -/
theorem pull_residual_subset {D E : Set Y} (anti : IsAntichain (· ≤ ·) D)
    (p : Y → Y) (hp : ∀ e ∈ E, p e ∈ D ∧ p e ≤ e) {B : Set Y} (hB : B ⊆ D) :
    residual (pull E p B) ⊆ residual E ∪ residual B := by
  intro y hy
  by_cases h : y ∈ residual E
  · exact Or.inl h
  · right
    have h' : ∃ e ∈ E, e ≤ y := by
      by_contra hc
      exact h fun e he hey => hc ⟨e, he, hey⟩
    obtain ⟨e, heE, hey⟩ := h'
    intro b hb hby
    obtain ⟨hpD, hpe⟩ := hp e heE
    have : p e = b := ancestor_unique forest anti hpD (hB hb) (le_trans hpe hey) hby
    exact hy e ⟨heE, this ▸ hb⟩ hey

end Forest

section Minimal

variable {Y : Type u} [PartialOrder Y]

/-- Minimal elements of a set. -/
def minimals' (S : Set Y) : Set Y := {y | y ∈ S ∧ ∀ z ∈ S, z ≤ y → z = y}

theorem minimals'_antichain (S : Set Y) : IsAntichain (· ≤ ·) (minimals' S) := by
  intro a ha b hb hne hab
  exact hne (hb.2 a ha.1 hab)

/-- With finite (well-founded) root paths, every set lies in the cone of its
minimal elements. So every selection contains an exact antichain with the
same cone; the discarded vertices are the selected vertices with a selected
strict ancestor. -/
theorem subset_cone_minimals (hwf : WellFounded (· < · : Y → Y → Prop)) (S : Set Y) :
    S ⊆ {y | ∃ a ∈ minimals' S, a ≤ y} := by
  intro y hy
  have hne : ({z | z ∈ S ∧ z ≤ y} : Set Y).Nonempty := ⟨y, hy, le_rfl⟩
  obtain ⟨m, ⟨hmS, hmy⟩, hmin⟩ := hwf.has_min _ hne
  refine ⟨m, ⟨hmS, fun z hz hzm => ?_⟩, hmy⟩
  by_contra hzne
  exact hmin z ⟨hz, le_trans hzm hmy⟩ (lt_of_le_of_ne hzm hzne)

/-- Common refinement of two destructive families: the minimal elements of the
intersection of their cones form an antichain whose residual lies in the union
of the two residuals. Destructive antichains are therefore directed under
refinement. -/
theorem common_refinement (hwf : WellFounded (· < · : Y → Y → Prop)) (D D' : Set Y) :
    let M := minimals' ({y | ∃ a ∈ D, a ≤ y} ∩ {y | ∃ a ∈ D', a ≤ y})
    IsAntichain (· ≤ ·) M ∧
      M ⊆ {y | ∃ a ∈ D, a ≤ y} ∩ {y | ∃ a ∈ D', a ≤ y} ∧
      {y | ∀ a ∈ M, ¬ a ≤ y} ⊆ {y | ∀ a ∈ D, ¬ a ≤ y} ∪ {y | ∀ a ∈ D', ¬ a ≤ y} := by
  intro M
  refine ⟨minimals'_antichain _, fun y hy => hy.1, ?_⟩
  intro y hy
  by_contra h
  have hA : ∃ a ∈ D, a ≤ y := by
    by_contra hc
    exact h (Or.inl fun a ha hay => hc ⟨a, ha, hay⟩)
  have hB : ∃ a ∈ D', a ≤ y := by
    by_contra hc
    exact h (Or.inr fun a ha hay => hc ⟨a, ha, hay⟩)
  obtain ⟨m, hm, hmy⟩ := subset_cone_minimals hwf
    ({y | ∃ a ∈ D, a ≤ y} ∩ {y | ∃ a ∈ D', a ≤ y}) ⟨hA, hB⟩
  exact hy m hm hmy

/-- **Descent by raylessness.** If there is no infinite strictly ascending
chain, and the small family contains singletons, then every non-small set
contains a non-small set in which every vertex has small cone. -/
theorem descent (Small : Set Y → Prop)
    (mono : ∀ {A B : Set Y}, A ⊆ B → Small B → Small A)
    (union : ∀ {A B : Set Y}, Small A → Small B → Small (A ∪ B))
    (single : ∀ y : Y, Small {y})
    (rayless : WellFounded (fun a b : Y => b < a))
    {X : Set Y} (hX : ¬ Small X) :
    ∃ Z ⊆ X, ¬ Small Z ∧ ∀ y ∈ Z, Small {z | z ∈ Z ∧ y ≤ z} := by
  classical
  by_cases hN : ({a | a ∈ X ∧ ¬ Small {z | z ∈ X ∧ a ≤ z}} : Set Y).Nonempty
  · obtain ⟨a, ⟨haX, hafull⟩, hmax⟩ := rayless.has_min _ hN
    refine ⟨{z | z ∈ X ∧ a ≤ z} \ {a}, fun z (hz : z ∈ {z | z ∈ X ∧ a ≤ z} \ {a}) => hz.1.1,
      ?_, ?_⟩
    · intro hsmall
      apply hafull
      refine mono ?_ (union hsmall (single a))
      intro z hz
      by_cases h : z = a
      · exact Or.inr h
      · exact Or.inl ⟨hz, h⟩
    · intro y hy
      have hlt : a < y := lt_of_le_of_ne hy.1.2 (fun h => hy.2 h.symm)
      have hyN : ¬ (y ∈ X ∧ ¬ Small {z | z ∈ X ∧ y ≤ z}) := fun h => hmax y h hlt
      have hys : Small {z | z ∈ X ∧ y ≤ z} := by
        by_contra hc
        exact hyN ⟨hy.1.1, hc⟩
      refine mono ?_ hys
      intro z hz
      exact ⟨hz.1.1.1, hz.2⟩
  · refine ⟨X, subset_rfl, hX, fun y hy => ?_⟩
    by_contra hc
    exact hN ⟨y, hy, hc⟩

end Minimal

section Levels

variable {Y : Type u}

/-- Finitely many small levels have small union. -/
theorem lower_levels_small (Small : Set Y → Prop)
    (union : ∀ {A B : Set Y}, Small A → Small B → Small (A ∪ B))
    (empty : Small ∅)
    (ht : Y → ℕ) (levels : ∀ n, Small {y | ht y = n}) :
    ∀ n, Small {y | ht y < n} := by
  intro n
  induction n with
  | zero => simpa using empty
  | succ n ih =>
    have : {y | ht y < n + 1} = {y | ht y < n} ∪ {y | ht y = n} := by
      ext y
      change ht y < n + 1 ↔ ht y < n ∨ ht y = n
      omega
    rw [this]
    exact union ih (levels n)

end Levels

section Caps

/-- **Cap extraction, cardinal core.** An indexed family of ordinals below
`α`, of cardinality at least `η`, has `η` members below one common cap,
provided `α` has a cofinal family of caps indexed by fewer than `cf η`
elements. -/
theorem cap_extraction {ι Λ : Type u} (f : ι → Ordinal.{v}) (s : Λ → Ordinal.{v})
    (α : Ordinal.{v}) (hsα : ∀ ξ, s ξ < α) (hcof : ∀ i, ∃ ξ, f i < s ξ)
    (η : Cardinal.{u}) (hη : η ≤ #ι) (hinf : ℵ₀ ≤ η) (hΛ : #Λ < η.ord.cof) :
    ∃ γ < α, η ≤ #{i // f i < γ} := by
  choose g hg using hcof
  obtain ⟨ξ, hξ⟩ := infinite_pigeonhole_card g η hη hinf hΛ
  refine ⟨s ξ, hsα ξ, le_trans hξ ?_⟩
  let F : g ⁻¹' {ξ} → {i // f i < s ξ} := fun i =>
    ⟨i.1, by
      have h : g i.1 = ξ := i.2
      exact lt_of_lt_of_eq (hg i.1) (congrArg s h)⟩
  refine mk_le_of_injective (f := F) ?_
  intro a b hab
  apply Subtype.ext
  have := congrArg Subtype.val hab
  exact this

/-- Any `χ` labels of a cover with fewer than `χ` omissions at each point
cover every point. -/
theorem labels_cover {α ι : Type u} (S : ι → Set α) (χ : Cardinal.{u})
    (omits : ∀ x, #{i // x ∉ S i} < χ) (J : Set ι) (hJ : χ ≤ #J) :
    ∀ x, ∃ j ∈ J, x ∈ S j := by
  intro x
  by_contra h
  have h' : ∀ j ∈ J, x ∉ S j := fun j hj hx => h ⟨j, hj, hx⟩
  let F : J → {i // x ∉ S i} := fun j => ⟨j.1, h' j.1 j.2⟩
  have hsub : #J ≤ #{i // x ∉ S i} := by
    refine mk_le_of_injective (f := F) ?_
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    exact this
  exact absurd (lt_of_le_of_lt (le_trans hJ hsub) (omits x)) (lt_irrefl _)

/-- **Cardinality obstruction for capped covers.** If at least `χ` labels
carry pieces of cardinality at most `μ`, then the covered set has cardinality
at most `#J * μ`. -/
theorem capped_card_le {α ι : Type u} (S : ι → Set α) (χ μ : Cardinal.{u})
    (omits : ∀ x, #{i // x ∉ S i} < χ) (J : Set ι) (hJ : χ ≤ #J)
    (cap : ∀ j ∈ J, #(S j) ≤ μ) :
    #α ≤ #J * μ := by
  have hcov : (Set.univ : Set α) ⊆ ⋃ j : J, S j.1 := by
    intro x _
    obtain ⟨j, hj, hx⟩ := labels_cover S χ omits J hJ x
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  calc #α = #(Set.univ : Set α) := mk_univ.symm
    _ ≤ #(⋃ j : J, S j.1) := mk_le_mk_of_subset hcov
    _ ≤ #J * ⨆ j : J, #(S j.1) := mk_iUnion_le _
    _ ≤ #J * μ := by
        gcongr
        exact ciSup_le' fun j => cap j.1 j.2

end Caps

end Erdos601.Projections

#print axioms Erdos601.Projections.projection_identity
#print axioms Erdos601.Projections.projection_compose
#print axioms Erdos601.Projections.pull_residual_subset
#print axioms Erdos601.Projections.subset_cone_minimals
#print axioms Erdos601.Projections.common_refinement
#print axioms Erdos601.Projections.descent
#print axioms Erdos601.Projections.lower_levels_small
#print axioms Erdos601.Projections.cap_extraction
#print axioms Erdos601.Projections.capped_card_le
