import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Rank

namespace Erdos601.RankConcentration

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

/-- The set of null sets, with the closure properties used by the rank
argument. Completeness is uniform over all index types in this universe. -/
structure CompleteIdeal (X : Type u) (η : Cardinal.{u}) where
  small : Set X → Prop
  downward : ∀ ⦃A B⦄, A ⊆ B → small B → small A
  proper : ¬ small univ
  union_lt : ∀ {J : Type u}, #J < η → ∀ A : J → Set X,
    (∀ j, small (A j)) → small (⋃ j, A j)

variable {X L : Type u} {η : Cardinal.{u}} [Fact (ℵ₀ < η)]
variable [LinearOrder L] [WellFoundedLT L]

def restrict (I : CompleteIdeal X η) (A : Set X) (positive : ¬ I.small A) :
    CompleteIdeal X η where
  small B := I.small (B ∩ A)
  downward := by
    intro B C h hC
    exact I.downward (inter_subset_inter_left A h) hC
  proper := by simpa using positive
  union_lt hJ B hB := by
    rw [iUnion_inter]
    exact I.union_lt hJ (fun j => B j ∩ A) hB

def Below (I : CompleteIdeal X η) (f g : X → L) : Prop :=
  I.small {x | ¬ f x < g x}

theorem below_wellFounded (I : CompleteIdeal X η) :
    WellFounded (Below (L := L) I) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  let exceptions (n : ℕ) : Set X := {x | ¬ f (n + 1) x < f n x}
  have hNat : #(ULift.{u} ℕ) < η := by simpa using (Fact.out : ℵ₀ < η)
  have null := I.union_lt hNat (fun i => exceptions i.down) (fun i => hf i.down)
  have proper : ¬ (univ : Set X) ⊆ ⋃ i : ULift.{u} ℕ, exceptions i.down :=
    fun h => I.proper (I.downward h null)
  obtain ⟨x, -, hx⟩ := not_subset.mp proper
  have descending (n : ℕ) : f (n + 1) x < f n x := by
    by_contra h
    exact hx (mem_iUnion.mpr ⟨ULift.up n, h⟩)
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt : WellFounded ((· < ·) : L → L → Prop))).false
    ⟨fun n => f n x, descending⟩

instance (I : CompleteIdeal X η) : IsWellFounded (X → L) (Below I) :=
  ⟨below_wellFounded I⟩

noncomputable def rank (I : CompleteIdeal X η) (f : X → L) : Ordinal.{u} :=
  IsWellFounded.rank (Below I) f

theorem rank_le_restrict (I : CompleteIdeal X η) (A : Set X) (positive : ¬ I.small A)
    (f : X → L) : rank I f ≤ rank (restrict I A positive) f := by
  refine (below_wellFounded (L := L) I).induction
    (C := fun g => rank I g ≤ rank (restrict I A positive) g) f ?_
  intro f ih
  unfold rank at *
  rw [IsWellFounded.rank_eq (Below I) f]
  apply Ordinal.iSup_le
  intro g
  have below : Below (restrict I A positive) g.val f := I.downward inter_subset_left g.property
  exact Order.succ_le_of_lt ((ih _ g.property).trans_lt (IsWellFounded.rank_lt_of_rel below))

private theorem rank_restrict_congr (I : CompleteIdeal X η) (A : Set X)
    (positive : ¬ I.small A) {f g : X → L} (agree : ∀ x ∈ A, f x = g x) :
    rank (restrict I A positive) f = rank (restrict I A positive) g := by
  let J := restrict I A positive
  have preds : ∀ h, Below J h f ↔ Below J h g := by
    intro h
    change I.small ({x | ¬ h x < f x} ∩ A) ↔ I.small ({x | ¬ h x < g x} ∩ A)
    have eq : ({x | ¬ h x < f x} ∩ A) = ({x | ¬ h x < g x} ∩ A) := by
      ext x
      by_cases hx : x ∈ A
      · simp [hx, agree x hx]
      · simp [hx]
    rw [eq]
  apply le_antisymm
  · unfold rank
    rw [IsWellFounded.rank_eq (Below J) f]
    exact Ordinal.iSup_le fun h =>
      Order.succ_le_of_lt (IsWellFounded.rank_lt_of_rel ((preds h.val).mp h.property))
  · unfold rank
    rw [IsWellFounded.rank_eq (Below J) g]
    exact Ordinal.iSup_le fun h =>
      Order.succ_le_of_lt (IsWellFounded.rank_lt_of_rel ((preds h.val).mpr h.property))

private theorem le_rank_of_fibers (I : CompleteIdeal X η) {J : Type u} (cardLt : #J < η)
    (color : X → J) (α : Ordinal.{u}) (f : X → L)
    (fiberBound : ∀ j (positive : ¬ I.small {x | color x = j}),
      α ≤ rank (restrict I {x | color x = j} positive) f) : α ≤ rank I f := by
  classical
  revert f
  induction α using Ordinal.lt_wf.induction with
  | h α ih =>
    intro f fiberBound
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with hzero | ⟨β, rfl⟩ | hlim
    · have eq : α = 0 := le_antisymm (hzero (zero_le : (0 : Ordinal) ≤ α)) zero_le
      exact eq.symm ▸ zero_le
    · let A (j : J) : Set X := {x | color x = j}
      have find (j : J) (positive : ¬ I.small (A j)) : ∃ g : X → L,
          Below (restrict I (A j) positive) g f ∧ β ≤ rank (restrict I (A j) positive) g := by
        have bound := (Order.lt_succ β).trans_le (fiberBound j positive)
        unfold rank at bound
        rw [IsWellFounded.rank_eq (Below (restrict I (A j) positive)) f, Ordinal.lt_iSup_iff] at bound
        obtain ⟨g, hg⟩ := bound
        exact ⟨g.val, g.property, Order.lt_succ_iff.mp hg⟩
      let child (j : J) : X → L := if hp : ¬ I.small (A j) then (find j hp).choose else f
      let g (x : X) := child (color x) x
      have agree (j : J) (x : X) (hx : x ∈ A j) : g x = child j x := by
        change color x = j at hx
        simp only [g, hx]
      have belowChild (j : J) (positive : ¬ I.small (A j)) :
          Below (restrict I (A j) positive) (child j) f ∧
            β ≤ rank (restrict I (A j) positive) (child j) := by
        simpa only [child, dif_pos positive] using (find j positive).choose_spec
      have below : Below I g f := by
        apply I.downward (B := ⋃ j, ({x | ¬ g x < f x} ∩ A j))
        · exact fun x hx => mem_iUnion.mpr ⟨color x, hx, rfl⟩
        · apply I.union_lt cardLt
          intro j
          by_cases hp : I.small (A j)
          · exact I.downward inter_subset_right hp
          · have sub : {x | ¬ g x < f x} ∩ A j ⊆ {x | ¬ child j x < f x} ∩ A j := by
              intro x hx
              exact ⟨fun h => hx.1 (by rwa [agree j x hx.2]), hx.2⟩
            exact I.downward sub (belowChild j hp).1
      have lower : β ≤ rank I g := by
        apply ih β (Order.lt_succ β)
        intro j positive
        rw [rank_restrict_congr I (A j) positive (agree j)]
        exact (belowChild j positive).2
      exact Order.succ_le_of_lt (lower.trans_lt (IsWellFounded.rank_lt_of_rel below))
    · by_contra! low
      have next := hlim.succ_lt low
      apply (Order.lt_succ (rank I f)).not_ge
      exact ih _ next f (fun j positive => next.le.trans (fiberBound j positive))

/-- Some positive fiber of a coloring with fewer colors than the ideal's
completeness bound preserves a profile's rank exactly. -/
theorem rank_preserving_fiber (I : CompleteIdeal X η) {J : Type u} (colors : #J < η)
    (color : X → J) (f : X → L) :
    ∃ j, ∃ positive : ¬ I.small {x | color x = j},
      rank (restrict I {x | color x = j} positive) f = rank I f := by
  classical
  by_contra! noFiber
  apply (Order.lt_succ (rank I f)).not_ge
  apply le_rank_of_fibers I colors color
  intro j positive
  exact Order.succ_le_of_lt
    (lt_of_le_of_ne (rank_le_restrict I _ positive f) (noFiber j positive).symm)

/-- No profile with values in an ordinal of cardinality below the
completeness bound has rank reaching that ordinal. -/
theorem rank_lt_of_short_ordinal {b : Ordinal.{u}} (I : CompleteIdeal X η)
    (few : b.card < η) (f : X → b.ToType) : rank I f < b := by
  classical
  have short : #b.ToType < η := by rwa [Cardinal.mk_toType]
  have constant (s : b.ToType) : ∀ J : CompleteIdeal X η,
      rank J (fun _ : X => s) ≤ (s : Ordinal) := by
    refine wellFounded_lt.induction (C := fun t : b.ToType =>
      ∀ J : CompleteIdeal X η, rank J (fun _ : X => t) ≤ (t : Ordinal)) s ?_
    intro s ih J
    unfold rank
    rw [IsWellFounded.rank_eq (Below J) (fun _ : X => s)]
    apply Ordinal.iSup_le
    intro g
    apply Order.succ_le_of_lt
    obtain ⟨t, positive, same⟩ := rank_preserving_fiber J short g.val g.val
    have before : t < s := by
      by_contra h
      apply positive
      apply J.downward (B := {x | ¬ g.val x < s}) _ g.property
      intro x hx lt
      exact h ((show g.val x = t from hx) ▸ lt)
    change rank J g.val < (s : Ordinal)
    rw [← same, rank_restrict_congr J _ positive (fun _ hx => hx)]
    exact (ih _ before _).trans_lt (Ordinal.ToType.mk.symm.strictMono before)
  obtain ⟨s, positive, same⟩ := rank_preserving_fiber I short f f
  rw [← same, rank_restrict_congr I _ positive (fun _ hx => hx)]
  exact (constant s _).trans_lt s.toOrd.property

/-- Collect the forbidden block indices on a rank-preserving fiber. A
uniform cardinal size bound on that fiber is enough even when the block
cardinal is singular and its forbidden sets are cofinal. -/
theorem rank_preserving_block (I : CompleteIdeal X η) {J B : Type u}
    (colors : #J < η) (manyBlocks : ℵ₀ ≤ #B) (fewLabels : #X < #B)
    (color : X → J) (bounds : J → Cardinal.{u}) (belowBlocks : ∀ j, bounds j < #B)
    (forbidden : X → Set B) (bounded : ∀ x, #(forbidden x) ≤ bounds (color x))
    (omits : B → Set X) (smallOmits : ∀ b, I.small (omits b))
    (f : X → L) (next : B → X → L)
    (step : ∀ b x, b ∉ forbidden x → x ∉ omits b → next b x < f x) :
    ∃ b j, ∃ positive : ¬ I.small {x | color x = j},
      rank (restrict I {x | color x = j} positive) f = rank I f ∧
      Below (restrict I {x | color x = j} positive) (next b) f := by
  classical
  obtain ⟨j, positive, equalRank⟩ := rank_preserving_fiber I colors color f
  let A : Set X := {x | color x = j}
  let U : Set B := ⋃ x : A, forbidden x.val
  have smallU : #U < #B := by
    calc
      #U ≤ #A * ⨆ x : A, #(forbidden x.val) := Cardinal.mk_iUnion_le _
      _ ≤ #X * bounds j := mul_le_mul' (Cardinal.mk_subtype_le _) (ciSup_le' fun x => by
        simpa only [show color x.val = j from x.property] using bounded x.val)
      _ < #B := Cardinal.mul_lt_of_lt manyBlocks fewLabels (belowBlocks j)
  obtain ⟨b, -, fresh⟩ := Set.not_subset.mp (show ¬ (univ : Set B) ⊆ U from fun h =>
    (not_lt_of_ge (by simpa using Cardinal.mk_le_mk_of_subset h)) smallU)
  refine ⟨b, j, positive, equalRank, I.downward ?_ (smallOmits b)⟩
  intro x hx
  by_contra notOmitted
  exact hx.1 (step b x (fun hit => fresh (mem_iUnion.mpr ⟨⟨x, hx.2⟩, hit⟩)) notOmitted)

end Erdos601.RankConcentration

#print axioms Erdos601.RankConcentration.rank_preserving_fiber
#print axioms Erdos601.RankConcentration.rank_lt_of_short_ordinal
#print axioms Erdos601.RankConcentration.rank_preserving_block
