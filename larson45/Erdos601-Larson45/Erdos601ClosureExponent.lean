import Erdos601OrdinalCoverDescent

/-!
# Positive powers at closure points of the rank function

This file formalizes the no-cover rank argument recorded in the notes at
line 4879 (the uncovered power of 4833) and combines it with the parallel
antichain theorem.

Fix a regular base cardinal `κ` and a regular label cardinal `label` with
`ℵ₀ < label < κ`. Let `I` be the ideal of sets of labels of cardinality
below `label`. An exponent `ξ` is *closed* when every profile into a smaller
ordinal has rank below `ξ` modulo every positive restriction of `I`.

* `no_cover_at_closed_exponent`: if `ξ` is a successor limit of cofinality
  below `label` and is closed, then `κ ^ ξ` has no label-indexed cover by
  pieces of smaller type, even with fewer than `label` omissions per point.
* `closed_exponent_partition`: under the same hypotheses `P(κ ^ ξ)` holds.
* `iterationLimit`: the ω-limit of the iteration `b ↦ max (H b) b + 1` from
  any start, where `H b` bounds the successors of all such ranks with values
  at most `b`. It is closed, of countable cofinality and a successor limit,
  so `iteration_partition` gives `P(κ ^ iterationLimit b₀)`.

With `κ = ω₂` and `label = ω₁` this is the exponent `d` of 4833.
-/

namespace Erdos601.ClosureExponent

open Set Cardinal Ordinal
open scoped Cardinal Ordinal
open Erdos601.RankConcentration

universe u

variable {κ label : Cardinal.{u}}

/-- The ideal of label sets of cardinality below `label`. -/
def cardinalIdeal (regular : label.IsRegular) :
    CompleteIdeal label.ord.ToType label where
  small A := #A < label
  downward := by
    intro _ _ subset small
    exact (Cardinal.mk_le_mk_of_subset subset).trans_lt small
  proper := by simp only [Cardinal.mk_univ, Cardinal.mk_ord_toType, lt_irrefl, not_false_eq_true]
  union_lt := fun h A small =>
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regular h).mpr small

/-- `ξ` is closed: every profile with values below a smaller ordinal has rank
below `ξ` modulo every positive restriction of the label ideal. -/
def Closed (regular : label.IsRegular) [Fact (ℵ₀ < label)] (ξ : Ordinal.{u}) : Prop :=
  ∀ b < ξ, ∀ (A : Set label.ord.ToType) (positive : ¬ (cardinalIdeal regular).small A)
    (r : label.ord.ToType → b.ToType),
    rank (restrict (cardinalIdeal regular) A positive) r < ξ

theorem no_cover_at_closed_exponent (regular : label.IsRegular) (unc : ℵ₀ < label)
    (base : κ.IsRegular) (short : label < κ)
    (ξ : Ordinal.{u}) (limit : Order.IsSuccLimit ξ) (cofShort : ξ.cof < label)
    (closed : @Closed label regular ⟨unc⟩ ξ) {width : Cardinal.{u}} (widthLe : width ≤ label) :
    ¬ OmissionProtection.HasCover (V := (κ.ord ^ ξ).ToType) label.ord.ToType width
      (κ.ord ^ ξ) := by
  classical
  let _ : Fact (ℵ₀ < label) := ⟨unc⟩
  let X := label.ord.ToType
  let I := cardinalIdeal regular
  have cardX : #X = label := Cardinal.mk_ord_toType _
  have nonzero : ξ ≠ 0 := limit.ne_bot
  rintro ⟨pieces, small, omitted⟩
  -- Leading exponents of the pieces, all below `ξ`.
  let ex (i : X) : Ordinal := Ordinal.log κ.ord (inheritedType (pieces i))
  have exLt (i : X) : ex i < ξ := Ordinal.lt_log_of_lt_opow nonzero (small i)
  -- A cofinal subset of `ξ` of cardinality `cof ξ` bounds every exponent.
  obtain ⟨U, cofinalU, typeU⟩ := Ordinal.exists_ord_cof_eq ξ.ToType
  have cardU : #U = ξ.cof := by
    rw [← Ordinal.card_type ((· < ·) : U → U → Prop), typeU, Cardinal.card_ord,
      Ordinal.cof_toType]
  have bound (i : X) : ∃ s : U, ex i ≤ (s.val : Ordinal) := by
    let p : ξ.ToType := Ordinal.ToType.mk ⟨ex i, exLt i⟩
    obtain ⟨q, hq, le⟩ := cofinalU p
    have le' : (p : Ordinal) ≤ (q : Ordinal) := Ordinal.ToType.mk.symm.monotone le
    exact ⟨⟨q, hq⟩, by simpa [p] using le'⟩
  choose color colorBound using bound
  let f (i : X) : ξ.ToType := Ordinal.ToType.mk ⟨ex i, exLt i⟩
  obtain ⟨s, positive, _⟩ := rank_preserving_fiber I (cardU ▸ cofShort) color f
  let A : Set X := {i | color i = s}
  let I' := restrict I A positive
  let b := Order.succ (s.val : Ordinal)
  have bLt : b < ξ := limit.succ_lt s.val.toOrd.property
  let val (i : X) : Ordinal := if i ∈ A then ex i else 0
  have val_lt (i : X) : val i < b := by
    by_cases hi : i ∈ A
    · have eq : color i = s := hi
      simpa only [val, if_pos hi, b, Order.lt_succ_iff] using (eq ▸ colorBound i)
    · simpa only [val, if_neg hi, b, Order.lt_succ_iff] using
        (zero_le : 0 ≤ (s.val : Ordinal))
  -- Empty the pieces outside the positive class.
  let S (i : X) := if i ∈ A then pieces i else ∅
  have live (x : (κ.ord ^ ξ).ToType) : I'.small {i | x ∉ S i} := by
    have smallOmissions : I.small {i | x ∉ pieces i} := by
      change #{i | x ∉ pieces i} < label
      exact (omitted x).trans_le widthLe
    apply I.downward (B := {i | x ∉ pieces i}) ?_ smallOmissions
    intro i hi
    exact fun hit => hi.1 (by simpa only [S, if_pos hi.2] using hit)
  let r (i : X) : b.ToType := Ordinal.ToType.mk ⟨val i, val_lt i⟩
  have cap (i : X) : Ordinal.log κ.ord (inheritedType (S i)) ≤ (r i : Ordinal) := by
    by_cases hi : i ∈ A
    · simp [S, hi, r, val, ex]
    · have emptyType : inheritedType (∅ : Set (κ.ord ^ ξ).ToType) = 0 :=
        Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance
      rw [show S i = ∅ by simp only [S, if_neg hi], emptyType, Ordinal.log_zero_right]
      exact zero_le
  have labels : #X < κ := cardX.symm ▸ short
  have lower := OrdinalCoverDescent.actual_cover_rank_of_regular_base base labels
    ξ b I' S live r cap
  exact (closed b bLt A positive r).not_ge lower

/-- `P(κ ^ ξ)` at a closed successor-limit exponent of cofinality below the label. -/
theorem closed_exponent_partition (regular : label.IsRegular) (unc : ℵ₀ < label)
    (base : κ.IsRegular) (short : label < κ)
    (ξ : Ordinal.{u}) (limit : Order.IsSuccLimit ξ) (cofShort : ξ.cof < label)
    (closed : @Closed label regular ⟨unc⟩ ξ) :
    Partition (κ.ord ^ ξ) := by
  have unccof : ℵ₀ < κ.ord.cof := by
    rw [base.cof_ord]
    exact unc.trans short
  have absorb : (1 : Ordinal) + ξ = ξ :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit limit)
  have eq : κ.ord * κ.ord ^ ξ = κ.ord ^ ξ := by
    rw [← Ordinal.opow_one_add, absorb]
  exact eq ▸ ParallelAntichains.ordinal_partition_of_no_cover (I := label.ord.ToType) unccof
    (by simpa only [Cardinal.mk_ord_toType] using short.le) (κ.ord ^ ξ)
    (no_cover_at_closed_exponent regular unc base short ξ limit cofShort closed unc.le)

section Iteration

variable (regular : label.IsRegular) [Fact (ℵ₀ < label)]

/-- The data of one profile: a value bound `c ≤ b`, a positive label set and
a profile with values below `c`. -/
def ProfileIndex (b : Ordinal.{u}) : Type (u + 1) :=
  Σ c : Iio (Order.succ b), Σ _ : {A : Set label.ord.ToType //
    ¬ (cardinalIdeal regular).small A}, label.ord.ToType → c.val.ToType

instance (b : Ordinal.{u}) : Small.{u} (ProfileIndex regular b) := by
  unfold ProfileIndex
  infer_instance

/-- `H b` bounds every such rank with value bound at most `b`. -/
noncomputable def H (b : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ p : ProfileIndex regular b,
    Order.succ (rank (restrict (cardinalIdeal regular) p.2.1.val p.2.1.property) p.2.2)

theorem rank_lt_H {b c : Ordinal.{u}} (le : c ≤ b) (A : Set label.ord.ToType)
    (positive : ¬ (cardinalIdeal regular).small A) (r : label.ord.ToType → c.ToType) :
    rank (restrict (cardinalIdeal regular) A positive) r < H regular b := by
  let p : ProfileIndex regular b := ⟨⟨c, Order.lt_succ_iff.mpr le⟩, ⟨A, positive⟩, r⟩
  exact (Order.lt_succ _).trans_le
    (Ordinal.le_iSup (fun p : ProfileIndex regular b =>
      Order.succ (rank (restrict (cardinalIdeal regular) p.2.1.val p.2.1.property) p.2.2)) p)

/-- The iteration `b₀, max (H b₀) b₀ + 1, …`. -/
noncomputable def iterate (b₀ : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => b₀
  | n + 1 => Order.succ (max (H regular (iterate b₀ n)) (iterate b₀ n))

/-- Its supremum. -/
noncomputable def iterationLimit (b₀ : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ n : ULift.{u} ℕ, iterate regular b₀ n.down

theorem iterate_lt_succ (b₀ : Ordinal.{u}) (n : ℕ) :
    iterate regular b₀ n < iterate regular b₀ (n + 1) :=
  (le_max_right _ _).trans_lt (Order.lt_succ _)

theorem iterate_lt_limit (b₀ : Ordinal.{u}) (n : ℕ) :
    iterate regular b₀ n < iterationLimit regular b₀ :=
  (iterate_lt_succ regular b₀ n).trans_le
    (Ordinal.le_iSup (fun m : ULift.{u} ℕ => iterate regular b₀ m.down) ⟨n + 1⟩)

theorem exists_iterate_gt (b₀ : Ordinal.{u}) {a : Ordinal.{u}}
    (lt : a < iterationLimit regular b₀) : ∃ n, a < iterate regular b₀ n := by
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp lt
  exact ⟨m.down, hm⟩

theorem iterationLimit_isSuccLimit (b₀ : Ordinal.{u}) :
    Order.IsSuccLimit (iterationLimit regular b₀) := by
  refine Order.IsSuccLimit.mk ?_ (Order.isSuccPrelimit_of_succ_lt ?_)
  · intro isMin
    have pos : (0 : Ordinal) < iterationLimit regular b₀ :=
      (bot_le (a := iterate regular b₀ 0)).trans_lt (iterate_lt_limit regular b₀ 0)
    exact absurd pos (not_lt.mpr (isMin (bot_le : (⊥ : Ordinal) ≤ _)))
  · intro a lt
    obtain ⟨n, hn⟩ := exists_iterate_gt regular b₀ lt
    exact (Order.succ_le_of_lt hn).trans_lt (iterate_lt_limit regular b₀ n)

theorem iterationLimit_cof_le (b₀ : Ordinal.{u}) :
    (iterationLimit regular b₀).cof ≤ ℵ₀ := by
  by_contra! large
  have lt : #(ULift.{u} ℕ) < (iterationLimit regular b₀).cof := by
    simpa only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using large
  exact (Ordinal.iSup_lt_of_lt_cof lt (fun m => iterate_lt_limit regular b₀ m.down)).false

theorem iterationLimit_closed (b₀ : Ordinal.{u}) :
    Closed regular (iterationLimit regular b₀) := by
  intro b lt A positive r
  obtain ⟨n, hn⟩ := exists_iterate_gt regular b₀ lt
  calc rank (restrict (cardinalIdeal regular) A positive) r
      < H regular (iterate regular b₀ n) := rank_lt_H regular hn.le A positive r
    _ ≤ max (H regular (iterate regular b₀ n)) (iterate regular b₀ n) := le_max_left _ _
    _ < iterate regular b₀ (n + 1) := Order.lt_succ _
    _ < iterationLimit regular b₀ := iterate_lt_limit regular b₀ (n + 1)

end Iteration

/-- End to end: for regular `κ` and regular `label` with `ℵ₀ < label < κ`,
the power of `κ` at the ω-limit of the rank iteration satisfies `P`.
With `κ = ω₂`, `label = ω₁` and `b₀ = ω₁ + 1` this is `P(ω₂ ^ d)` for the
exponent `d` of 4833. -/
theorem iteration_partition (regular : label.IsRegular) (unc : ℵ₀ < label)
    (base : κ.IsRegular) (short : label < κ) (b₀ : Ordinal.{u}) :
    Partition (κ.ord ^ @iterationLimit label regular ⟨unc⟩ b₀) := by
  let _ : Fact (ℵ₀ < label) := ⟨unc⟩
  exact closed_exponent_partition regular unc base short _
    (iterationLimit_isSuccLimit regular b₀)
    ((iterationLimit_cof_le regular b₀).trans_lt unc)
    (iterationLimit_closed regular b₀)

end Erdos601.ClosureExponent

#print axioms Erdos601.ClosureExponent.no_cover_at_closed_exponent
#print axioms Erdos601.ClosureExponent.closed_exponent_partition
#print axioms Erdos601.ClosureExponent.iterationLimit_closed
#print axioms Erdos601.ClosureExponent.iteration_partition
