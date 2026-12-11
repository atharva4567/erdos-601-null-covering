import Erdos601Graph
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-! Ground combinatorics of the stationary derivative and the embedding code.
The forcing interpretation and the construction of the antichains are external. -/

namespace Erdos601.TreeKernel

open Set Cardinal Order
open scoped Cardinal

section Pruning
variable {T I : Type*} [PartialOrder T] [LinearOrder I]
    (height : T → I) (filtration : I → Set T)

def cuts (U : Set T) (t : T) : Set I :=
  {δ | height t < δ ∧ ∃ u ∈ U, t ≤ u ∧ height u = δ ∧
    ∀ v < u, v ∈ U ∩ filtration δ}

def prune (U : Set T) : Set T :=
  {t | t ∈ U ∧ IsStationary (cuts height filtration U t)}

theorem prune_mono : Monotone (prune height filtration) := by
  rintro U V h t ⟨ht, hs⟩
  refine ⟨h ht, hs.mono ?_⟩
  rintro δ ⟨hlt, u, hu, htu, he, hv⟩
  exact ⟨hlt, u, h hu, htu, he, fun v hvu ↦ ⟨h (hv v hvu).1, (hv v hvu).2⟩⟩

/-- The greatest fixed point, presented as the union of postfixed sets. -/
def kernel : Set T :=
  {t | ∃ U : Set T, t ∈ U ∧ U ⊆ prune height filtration U}

theorem kernel_fixed :
    prune height filtration (kernel height filtration) = kernel height filtration := by
  ext t
  constructor
  · exact fun h ↦ h.1
  · rintro ⟨U, ht, hU⟩
    have hsub : U ⊆ kernel height filtration := fun v hv ↦ ⟨U, hv, hU⟩
    exact prune_mono height filtration hsub (hU ht)

theorem kernel_mono {F H : I → Set T} [WellFoundedLT I] (hcof : cof I ≠ ℵ₀)
    {C : Set I} (hC : IsClub C) (hFH : ∀ δ ∈ C, F δ ⊆ H δ) :
    kernel height F ⊆ kernel height H := by
  rintro t ⟨U, ht, hU⟩
  refine ⟨U, ht, ?_⟩
  intro u hu
  refine ⟨hu, ?_⟩
  intro D hD
  obtain ⟨δ, ⟨hlt, w, hw, huw, he, hv⟩, hc, hd⟩ :=
    (hU hu).2 (IsClub.inter hcof hC hD)
  exact ⟨δ, ⟨hlt, w, hw, huw, he,
    fun v hvw ↦ ⟨(hv v hvw).1, hFH δ hc (hv v hvw).2⟩⟩, hd⟩

/-- A relation transporting extensions and their earlier cuts on a club
transports membership in the stabilized tree. -/
theorem kernel_transport [WellFoundedLT I] (hcof : cof I ≠ ℵ₀) (R : T → T → Prop)
    (lift : ∀ t s, R t s → ∃ C : Set I, IsClub C ∧
      ∀ δ ∈ C, ∀ u, t ≤ u → height u = δ → (∀ v < u, v ∈ filtration δ) →
        height s < δ ∧ ∃ w, s ≤ w ∧ height w = δ ∧ R u w ∧
          ∀ z < w, z ∈ filtration δ ∧ ∃ v < u, R v z)
    {t s : T} (ht : t ∈ kernel height filtration) (hrs : R t s) :
    s ∈ kernel height filtration := by
  let K := kernel height filtration
  let V := {y | ∃ x ∈ K, R x y}
  refine ⟨V, ⟨t, ht, hrs⟩, ?_⟩
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨C, hC, hc⟩ := lift x y hxy
  have hpr : x ∈ prune height filtration K := by
    unfold K
    rw [kernel_fixed]
    exact hx
  refine ⟨⟨x, hx, hxy⟩, ?_⟩
  intro D hD
  obtain ⟨δ, ⟨_, u, hu, hxu, he, hv⟩, hδ, hd⟩ :=
    hpr.2 (IsClub.inter hcof hC hD)
  obtain ⟨hlt, w, hyw, hw, huw, hz⟩ :=
    hc δ hδ u hxu he (fun v hvu ↦ (hv v hvu).2)
  refine ⟨δ, ⟨hlt, w, ⟨u, hu, huw⟩, hyw, hw, ?_⟩, hd⟩
  intro z hzw
  obtain ⟨hm, v, hvu, hvz⟩ := hz z hzw
  exact ⟨⟨v, (hv v hvu).1, hvz⟩, hm⟩

end Pruning

section Coding
variable {J V : Type*}

/-- A countable list cannot exhaust the binary choices in a fresh chunk. -/
theorem fresh_chunk [Countable J] (pair : ℕ → Bool → V)
    (hd : ∀ n, pair n false ≠ pair n true) (old : J → ℕ → V) :
    ∃ r : ℕ → Bool, ∀ j, (fun n ↦ pair n (r n)) ≠ old j := by
  classical
  obtain ⟨idx, hi⟩ := exists_injective_nat J
  let r := fun n ↦ decide (∃ j, idx j = n ∧ pair n false = old j n)
  refine ⟨r, ?_⟩
  intro j h
  have he := congrFun h (idx j)
  change pair (idx j) (r (idx j)) = old j (idx j) at he
  by_cases hx : pair (idx j) false = old j (idx j)
  · have hr : r (idx j) = true := decide_eq_true ⟨j, rfl, hx⟩
    rw [hr] at he
    exact hd _ (hx.trans he.symm)
  · have hr : r (idx j) = false := by
      apply decide_eq_false
      rintro ⟨k, hk, heq⟩
      obtain rfl := hi hk
      exact hx heq
    rw [hr] at he
    exact hx he

/-- Simultaneous separation of all conditions in one well-ordered antichain.
Different conditions can supply entirely different pairs of possible values. -/
theorem separate_level [LinearOrder J] [WellFoundedLT J]
    (hc : ∀ j : J, Countable (Set.Iio j)) (pair : J → ℕ → Bool → V)
    (hd : ∀ j n, pair j n false ≠ pair j n true) :
    ∃ r : J → ℕ → Bool, Function.Injective (fun j n ↦ pair j n (r j n)) := by
  classical
  have fresh (j : J) (past : ∀ i : J, i < j → ℕ → Bool) :
      ∃ r : ℕ → Bool, ∀ i : Set.Iio j, (fun n ↦ pair j n (r n)) ≠
        (fun n ↦ pair i.val n (past i.val i.property n)) := by
    let _ := hc j
    exact fresh_chunk (pair j) (hd j) _
  let step := fun j past ↦ (fresh j past).choose
  let r := wellFounded_lt.fix (C := fun _ : J ↦ ℕ → Bool) step
  have diff (i j : J) (hij : i < j) :
      (fun n ↦ pair j n (r j n)) ≠ (fun n ↦ pair i n (r i n)) := by
    have he : r j = step j (fun i _ ↦ r i) := WellFounded.fix_eq _ _ _
    rw [he]
    exact (fresh j (fun i _ ↦ r i)).choose_spec ⟨i, hij⟩
  refine ⟨r, ?_⟩
  intro i j h
  exact le_antisymm (le_of_not_gt (fun hji ↦ diff j i hji h))
    (le_of_not_gt (fun hij ↦ diff i j hij h.symm))

/-- Choosing one element per ordered pair preserves order and independence. -/
theorem select_pairs [LinearOrder J] [LinearOrder V] (G : SimpleGraph V)
    (pair : J → Bool → V)
    (ho : ∀ i j, i < j → ∀ a b, pair i a < pair j b)
    (hi : ∀ i j a b, ¬ G.Adj (pair i a) (pair j b)) (r : J → Bool) :
    StrictMono (fun i ↦ pair i (r i)) ∧
      Erdos601.GraphIndependent G (Set.range fun i ↦ pair i (r i)) := by
  refine ⟨fun i j hij ↦ ho i j hij _ _, ?_⟩
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hi i j _ _

end Coding

section Reflection

variable {T I V : Type*} [PartialOrder T] [LinearOrder I]

/-- A label at each level is a whole countable sequence. Coherence on
predecessors and separation at the current level imply order reflection,
including when distinct nodes have all strict predecessors in common. -/
theorem reflects_extension (ht : T → I) (label : T → I → ℕ → V)
    (htmono : Monotone ht)
    (pred : ∀ y i, i ≤ ht y → ∃ z ≤ y, ht z = i)
    (coherent : ∀ x y, x ≤ y → ∀ i ≤ ht x, label x i = label y i)
    (sep : ∀ x y, ht x = ht y → label x (ht x) = label y (ht y) → x = y)
    (x y : T) :
    x ≤ y ↔ ht x ≤ ht y ∧ ∀ i ≤ ht x, label x i = label y i := by
  refine ⟨fun h ↦ ⟨htmono h, coherent x y h⟩, ?_⟩
  rintro ⟨hxy, he⟩
  obtain ⟨z, hzy, hz⟩ := pred y (ht x) hxy
  have hxz : x = z := by
    apply sep x z hz.symm
    rw [hz]
    exact (he _ le_rfl).trans (coherent z y hzy _ hz.ge).symm
  exact hxz ▸ hzy

/-- A specialization on a set of nodes rules out a strict chain there
indexed by any uncountable linear order. -/
theorem special_excludes_branch [Uncountable I] (K : Set T) (color : T → ℕ)
    (hs : ∀ x ∈ K, ∀ y ∈ K, x < y → color x ≠ color y)
    (b : I → T) (hb : StrictMono b) (hk : ∀ i, b i ∈ K) : False := by
  have hi : Function.Injective (fun i ↦ color (b i)) := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hs _ (hk i) _ (hk j) (hb h) he).elim
    · exact h
    · exact (hs _ (hk j) _ (hk i) (hb h) he.symm).elim
  exact not_countable (Function.Injective.countable hi)

end Reflection
end Erdos601.TreeKernel

#print axioms Erdos601.TreeKernel.prune_mono
#print axioms Erdos601.TreeKernel.kernel_fixed
#print axioms Erdos601.TreeKernel.kernel_mono
#print axioms Erdos601.TreeKernel.kernel_transport
#print axioms Erdos601.TreeKernel.fresh_chunk
#print axioms Erdos601.TreeKernel.separate_level
#print axioms Erdos601.TreeKernel.select_pairs
#print axioms Erdos601.TreeKernel.reflects_extension
#print axioms Erdos601.TreeKernel.special_excludes_branch
