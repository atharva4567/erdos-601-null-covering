import Erdos601CohenRows
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-! Support closure and preservation of decisions in the restricted
Cohen product. The forcing theorem is a separate written argument. -/
namespace Erdos601.Histories
open Set
variable {I V K : Type*} [LinearOrder I]

/-- Closure points for countably many read addresses per index.
The past is countable and every countable set is strictly bounded. -/
theorem support_club [WellFoundedLT I] (past : ∀ i : I, (Iio i).Countable)
    (bound : ∀ s : Set I, s.Countable → ∃ j, ∀ x ∈ s, x < j)
    (supp : I → Set K) (small : ∀ i, (supp i).Countable) (owner : K → I) :
    IsClub {δ | ∀ i < δ, ∀ k ∈ supp i, owner k < δ} := by
  classical
  constructor
  · intro s sub _ _ δ lub i hi k hk
    obtain ⟨a,ha,lt⟩ : ∃ a ∈ s, i < a := by
      by_contra! h
      exact hi.not_ge (lub.2 h)
    exact (sub ha i lt k hk).trans_le (lub.1 ha)
  · intro a
    have grow (b : I) : ∃ d, b < d ∧ ∀ i ≤ b, ∀ k ∈ supp i, owner k < d := by
      have h : (Iic b).Countable := ((past b).insert b).mono (fun _ h ↦
        (le_iff_eq_or_lt.mp h).imp_right (fun l ↦ l))
      obtain ⟨d,hd⟩ := bound _ (((h.biUnion (fun i _ ↦ small i)).image owner).insert b)
      refine ⟨d,hd _ (mem_insert _ _),fun i hi k hk ↦ hd _ ?_⟩
      exact Or.inr ⟨k,mem_iUnion₂.mpr ⟨i,hi,hk⟩,rfl⟩
    choose f lt spec using grow
    let g (n : ℕ) := f^[n] a
    obtain ⟨b,hb⟩ := bound _ (countable_range g)
    let U := upperBounds (range g)
    have nu : U.Nonempty := ⟨b,fun x hx ↦ (hb x hx).le⟩
    have aux : ∃ δ, IsLeast U δ :=
      ⟨wellFounded_lt.min U nu,wellFounded_lt.min_mem U nu,
        fun _ h ↦ le_of_not_gt (wellFounded_lt.not_lt_min U h)⟩
    obtain ⟨δ,hu,least⟩ := aux
    refine ⟨δ,?_,hu (show a ∈ range g from ⟨0,rfl⟩)⟩
    intro i hi k hk
    obtain ⟨n,hn⟩ : ∃ n, i ≤ g n := by
      by_contra! h
      apply hi.not_ge
      apply least
      rintro _ ⟨n,rfl⟩
      exact (h n).le
    have succ : f (g n) = g (n+1) := (Function.iterate_succ_apply' _ _ _).symm
    exact (spec (g n) i hn k hk).trans_le (hu ⟨n+1,succ.symm⟩)

theorem restrict_decision (p e : K → Option Bool) (S : Set K) [DecidablePred (· ∈ S)]
    (fin : {k | e k ≠ none}.Finite)
    (ext : ∀ k b, p k = some b → e k = some b)
    (B : Set K) (sep : Disjoint S B) :
    ∃ q : K → Option Bool, {k | q k ≠ none}.Finite ∧
      (∀ k b, p k = some b → q k = some b) ∧
      (∀ k ∈ S, q k = e k) ∧ (∀ k ∈ B, q k = p k) := by
  let q := fun k ↦ if k ∈ S then e k else p k
  refine ⟨q,fin.subset ?_,?_,fun k hk ↦ if_pos hk,
    fun k hk ↦ if_neg (disjoint_right.mp sep hk)⟩
  · intro k hk
    change q k ≠ none at hk
    change e k ≠ none
    by_cases h : k ∈ S
    · simpa [q,h] using hk
    · cases he : p k with
      | none => exact (hk (by simp [q,h,he])).elim
      | some b => simp [ext k b he]
  · intro k b h
    simp [q,h,ext k b h]

/-- An ancestor-minimal element of a selected set is independent
of the other minimal elements. If a point has no selected strict
ancestor then it belongs to this minimal set exactly when selected. -/
def roots (anc : V → V → Prop) (Z : Set V) :=
  {x ∈ Z | ∀ y ∈ Z, ¬anc y x}

theorem roots_equiv (anc : V → V → Prop) (Z : Set V)
    (trans : ∀ x y z, anc x y → anc y z → anc x z)
    (wf : WellFounded anc) (x : V) :
    (∀ y ∈ Z, ¬anc y x) ↔ ∀ y ∈ roots anc Z, ¬anc y x := by
  constructor
  · exact fun h y hy ↦ h y hy.1
  · intro h y hy e
    let M := {w ∈ Z | anc w x}
    have ne : M.Nonempty := ⟨y,hy,e⟩
    let z := wf.min M ne
    have spec : z ∈ M := wf.min_mem M ne
    exact h z ⟨spec.1,fun w hw he ↦ wf.not_lt_min M
      (show w ∈ M from ⟨hw,trans w z x he spec.2⟩) he⟩ spec.2

end Erdos601.Histories
#print axioms Erdos601.Histories.support_club
#print axioms Erdos601.Histories.restrict_decision
#print axioms Erdos601.Histories.roots_equiv
