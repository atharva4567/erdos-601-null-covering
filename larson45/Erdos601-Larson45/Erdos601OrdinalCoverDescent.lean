import Erdos601RankConcentration
import Erdos601ParallelAntichains
import Mathlib.SetTheory.Ordinal.FixedPoint

namespace Erdos601.OrdinalCoverDescent

open Set Cardinal Ordinal
open scoped Cardinal Ordinal
open Erdos601.RankConcentration

universe u

-- Successor products are represented by their consecutive lexicographic blocks.
private abbrev Product (a b : Ordinal.{u}) := b.ToType ×ₗ a.ToType

private theorem type_product (a b : Ordinal.{u}) : typeLT (Product a b) = a * b := by
  change Ordinal.type (Prod.Lex ((· < ·) : b.ToType → b.ToType → Prop)
    ((· < ·) : a.ToType → a.ToType → Prop)) = _
  rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType]

private theorem section_type_bound {a b : Ordinal.{u}} (S : Set (Product a b))
    (J : Set b.ToType) (t : Ordinal.{u})
    (full : ∀ j ∈ J, t ≤ inheritedType {x : a.ToType | toLex (j, x) ∈ S}) :
    t * inheritedType J ≤ inheritedType S := by
  classical
  let sectionAt (j : J) : Set a.ToType := {x | toLex (j.val, x) ∈ S}
  have embed (j : J) : Nonempty (((· < ·) : t.ToType → t.ToType → Prop) ↪r
      ((· < ·) : sectionAt j → sectionAt j → Prop)) :=
    Ordinal.type_le_iff'.mp ((Ordinal.type_toType _).trans_le (full j.val j.property))
  let e (j : J) := (embed j).some
  let f (x : J ×ₗ t.ToType) : S :=
    ⟨toLex ((ofLex x).1.val, (e (ofLex x).1 (ofLex x).2).val),
      (e (ofLex x).1 (ofLex x).2).property⟩
  have typeLex : typeLT (J ×ₗ t.ToType) = t * inheritedType J := by
    change Ordinal.type (Prod.Lex ((· < ·) : J → J → Prop)
      ((· < ·) : t.ToType → t.ToType → Prop)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_toType]
    rfl
  rw [← typeLex]
  apply (OrderEmbedding.ofStrictMono f ?_).ltEmbedding.ordinal_type_le
  intro x y lt
  change f x < f y
  rcases Prod.Lex.lt_iff.mp lt with h | ⟨h, h'⟩
  · exact Prod.Lex.lt_iff.mpr (Or.inl h)
  · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg Subtype.val h, ?_⟩)
    change (e (ofLex x).1 (ofLex x).2).val < (e (ofLex y).1 (ofLex y).2).val
    rw [h]
    exact (e (ofLex y).1).map_rel_iff.mpr h'

private theorem inherit_preimage_le {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W] (e : V ↪o W) (S : Set W) :
    inheritedType (e ⁻¹' S) ≤ inheritedType S := by
  let f : (e ⁻¹' S : Set V) → S := fun x => ⟨e x.val, x.property⟩
  have strict : StrictMono f := fun _ _ h => e.strictMono h
  exact (OrderEmbedding.ofStrictMono f strict).ltEmbedding.ordinal_type_le

variable {X T : Type u} {η κ : Cardinal.{u}} [Fact (ℵ₀ < η)]

private theorem one_lt_base (hκ : ℵ₀ ≤ κ) : 1 < κ.ord :=
  Ordinal.one_lt_omega0.trans_le (Cardinal.ord_aleph0 ▸ Cardinal.ord_le_ord.mpr hκ)

private theorem cover_rank_with_bounds (hκ : ℵ₀ ≤ κ) (short : #X < κ)
    (fewBounds : #T < η)
    (chooseBounds : ∀ E : X → Set κ.ord.ToType, (∀ i, #(E i) < κ) →
      ∃ bounds : T → Cardinal.{u}, (∀ s, bounds s < κ) ∧ (∀ i, ∃ s, #(E i) ≤ bounds s))
    (ξ b : Ordinal.{u}) (I : CompleteIdeal X η)
    (pieces : X → Set (κ.ord ^ ξ).ToType)
    (cover : ∀ x, I.small {i | x ∉ pieces i})
    (r : X → b.ToType)
    (cap : ∀ i, Ordinal.log κ.ord (inheritedType (pieces i)) ≤ (r i : Ordinal)) :
    ξ ≤ rank I r := by
  classical
  revert I pieces r
  induction ξ using Ordinal.lt_wf.induction with
  | h ξ ih =>
    intro I pieces cover r cap
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit ξ with hzero | ⟨a, rfl⟩ | hlim
    · have eq : ξ = 0 := le_antisymm (hzero (zero_le : (0 : Ordinal) ≤ ξ)) zero_le
      exact eq.symm ▸ zero_le
    · let V := (κ.ord ^ a).ToType
      let B := κ.ord.ToType
      let W := Product (κ.ord ^ a) κ.ord
      have htype : typeLT W = typeLT (κ.ord ^ Order.succ a).ToType := by
        rw [type_product, Ordinal.type_toType, Ordinal.opow_succ]
      let e : W ≃o (κ.ord ^ Order.succ a).ToType :=
        OrderIso.ofRelIsoLT (Ordinal.type_eq.mp htype).some
      let S (i : X) : Set W := e ⁻¹' pieces i
      let slice (j : B) (i : X) : Set V := {x | toLex (j, x) ∈ S i}
      let big (i : X) : Set B :=
        {j | κ.ord ^ (r i : Ordinal) ≤ inheritedType (slice j i)}
      have small (i : X) : #(big i) < κ := by
        apply lt_of_not_ge
        intro large
        have index : κ.ord ≤ inheritedType (big i) := by
          rwa [inheritedType, Cardinal.ord_le, Ordinal.card_type]
        have suble := section_type_bound (S i) (big i) (κ.ord ^ (r i : Ordinal))
          (fun _ h => h)
        have bound : κ.ord ^ Order.succ (r i : Ordinal) ≤ inheritedType (S i) := by
          rw [Ordinal.opow_succ]
          exact (mul_le_mul_right index _).trans suble
        have up := inherit_preimage_le e.toOrderEmbedding (pieces i)
        have strict := (Ordinal.lt_opow_succ_log_self (one_lt_base hκ)
          (inheritedType (pieces i))).trans_le
          (Ordinal.opow_le_opow_right (zero_lt_one.trans (one_lt_base hκ))
            (Order.succ_le_succ (cap i)))
        exact strict.not_ge (bound.trans up)
      obtain ⟨bounds, belowκ, coverBounds⟩ := chooseBounds big small
      choose color hcolor using coverBounds
      let trace (j : B) (i : X) : b.ToType := Ordinal.ToType.mk
        ⟨Ordinal.log κ.ord (inheritedType (slice j i)), by
          let e' : V ↪o W := OrderEmbedding.ofStrictMono (fun x => toLex (j, x))
            (fun _ _ lt => Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, lt⟩))
          have sub := (inherit_preimage_le e' (S i)).trans
            (inherit_preimage_le e.toOrderEmbedding (pieces i))
          exact ((Ordinal.log_mono_right κ.ord sub).trans (cap i)).trans_lt (r i).toOrd.property⟩
      have trace_eq (j : B) (i : X) : (trace j i : Ordinal) =
          Ordinal.log κ.ord (inheritedType (slice j i)) := by simp [trace]
      have ine : Nonempty V := Ordinal.nonempty_toType_iff.mpr
        (Ordinal.opow_ne_zero _ (zero_lt_one.trans (one_lt_base hκ)).ne')
      let x₀ : V := ine.some
      let omits (j : B) : Set X := {i | x₀ ∉ slice j i}
      have miss (j : B) : I.small (omits j) := cover (e (toLex (j, x₀)))
      have step : ∀ j i, j ∉ big i → i ∉ omits j → trace j i < r i := by
        intro j i good present
        have hit : x₀ ∈ slice j i := not_not.mp present
        have nz : inheritedType (slice j i) ≠ 0 := fun hz =>
          (Ordinal.type_eq_zero_iff_isEmpty.mp hz).false ⟨x₀, hit⟩
        have less : inheritedType (slice j i) < κ.ord ^ (r i : Ordinal) :=
          lt_of_not_ge good
        apply (Ordinal.ToType.mk (o := b)).symm.toRelIsoLT.map_rel_iff.mp
        change (trace j i : Ordinal) < (r i : Ordinal)
        rw [trace_eq]
        exact (Ordinal.lt_opow_iff_log_lt (one_lt_base hκ) nz).mp less
      have cardB : #B = κ := Cardinal.mk_ord_toType κ
      obtain ⟨j, s, pos, equalRank, desc⟩ :=
        rank_preserving_block I fewBounds (cardB.symm ▸ hκ) (cardB.symm ▸ short)
          color bounds (fun s => cardB.symm ▸ belowκ s) big hcolor omits miss r trace step
      let C : Set X := {i | color i = s}
      let I' := restrict I C pos
      have cov' (x : V) : I'.small {i | x ∉ slice j i} :=
        I.downward inter_subset_left (cover (e (toLex (j, x))))
      have lower := ih a (Order.lt_succ a) I' (slice j) cov' (trace j)
        (fun i => (trace_eq j i).symm.le)
      exact Order.succ_le_of_lt ((lower.trans_lt (IsWellFounded.rank_lt_of_rel desc)).trans_le equalRank.le)
    · by_contra! tooLow
      let a := Order.succ (rank I r)
      have smallA : a < ξ := hlim.succ_lt tooLow
      have typeLe : typeLT (κ.ord ^ a).ToType ≤ typeLT (κ.ord ^ ξ).ToType := by
        rw [Ordinal.type_toType, Ordinal.type_toType]
        exact Ordinal.opow_le_opow_right (zero_lt_one.trans (one_lt_base hκ)) smallA.le
      let e := OrderEmbedding.ofStrictMono (Ordinal.type_le_iff'.mp typeLe).some
        (fun _ _ h => (Ordinal.type_le_iff'.mp typeLe).some.map_rel_iff.mpr h)
      have cap' (i : X) : Ordinal.log κ.ord (inheritedType (e ⁻¹' pieces i)) ≤ (r i : Ordinal) :=
        (Ordinal.log_mono_right _ (inherit_preimage_le e (pieces i))).trans (cap i)
      have lower := ih a smallA I (fun i => e ⁻¹' pieces i) (fun x => cover (e x)) r cap'
      exact (Order.lt_succ (rank I r)).not_ge lower

/-- Fewer than η cardinal bounds cofinal in κ supply the successor step
in the actual ordinal-cover rank calculation, including at singular κ. -/
theorem actual_cover_rank (hκ : ℵ₀ ≤ κ) (short : #X < κ)
    (bounds : T → Cardinal.{u}) (fewBounds : #T < η) (belowκ : ∀ s, bounds s < κ)
    (cofinal : ∀ a < κ, ∃ s, a ≤ bounds s)
    (ξ b : Ordinal.{u}) (I : CompleteIdeal X η)
    (pieces : X → Set (κ.ord ^ ξ).ToType)
    (cover : ∀ x, I.small {i | x ∉ pieces i})
    (r : X → b.ToType)
    (cap : ∀ i, Ordinal.log κ.ord (inheritedType (pieces i)) ≤ (r i : Ordinal)) :
    ξ ≤ rank I r :=
  cover_rank_with_bounds hκ short fewBounds
    (fun E small => ⟨bounds, belowκ, fun i => cofinal #(E i) (small i)⟩)
    ξ b I pieces cover r cap

/-- At a regular base one common bound suffices for each successor step.
No arithmetic estimates on bounded profile spaces are used. -/
theorem actual_cover_rank_of_regular_base (regular : κ.IsRegular) (short : #X < κ)
    (ξ b : Ordinal.{u}) (I : CompleteIdeal X η)
    (pieces : X → Set (κ.ord ^ ξ).ToType)
    (cover : ∀ x, I.small {i | x ∉ pieces i})
    (r : X → b.ToType)
    (cap : ∀ i, Ordinal.log κ.ord (inheritedType (pieces i)) ≤ (r i : Ordinal)) :
    ξ ≤ rank I r := by
  have singleton : #(PUnit.{u + 1}) < η := by
    rw [Cardinal.mk_punit]
    exact Cardinal.one_lt_aleph0.trans (Fact.out : ℵ₀ < η)
  apply cover_rank_with_bounds regular.aleph0_le short singleton _ ξ b I pieces cover r cap
  intro E small
  refine ⟨fun _ => #(⋃ i, E i), fun _ => ?_, fun i => ⟨PUnit.unit, ?_⟩⟩
  · exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regular short).mpr small
  · exact Cardinal.mk_le_mk_of_subset (subset_iUnion E i)

private theorem rank_card_le {Y L : Type u} {label : Cardinal.{u}} [Fact (ℵ₀ < label)]
    [LinearOrder L] [WellFoundedLT L] (I : CompleteIdeal Y label) (r : Y → L) :
    (rank I r).card ≤ #(Y → L) := by
  classical
  rw [← Cardinal.mk_toType]
  have labels (a : (rank I r).ToType) : ∃ f : Y → L, rank I f = (a : Ordinal) :=
    IsWellFounded.mem_range_rank_of_le (r := Below I) a.toOrd.property.le
  choose f h using labels
  apply Cardinal.mk_le_of_injective (f := f)
  intro a b eq
  apply Ordinal.ToType.mk.symm.injective
  exact Subtype.ext ((h a).symm.trans ((congrArg (rank I) eq).trans (h b)))

private def cardinalIdeal {label : Cardinal.{u}} (regular : label.IsRegular) :
    CompleteIdeal label.ord.ToType label where
  small A := #A < label
  downward := by
    intro _ _ subset small
    exact (Cardinal.mk_le_mk_of_subset subset).trans_lt small
  proper := by simp only [Cardinal.mk_univ, Cardinal.mk_ord_toType, lt_irrefl, not_false_eq_true]
  union_lt := fun h A small =>
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regular h).mpr small

private theorem cofinal_ord_bounds (κ : Cardinal.{u}) :
    ∃ U : Set κ.ord.ToType, IsCofinal U ∧ #U = κ.ord.cof ∧
      ∀ ν : Cardinal.{u}, ν < κ → ∃ s : U, ν ≤ (s.val : Ordinal).card := by
  obtain ⟨U, cofinalU, typeU⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
  have cardU : #U = κ.ord.cof := by
    rw [← Ordinal.card_type ((· < ·) : U → U → Prop), typeU, Cardinal.card_ord, Ordinal.cof_toType]
  refine ⟨U, cofinalU, cardU, ?_⟩
  intro ν lt
  let p : κ.ord.ToType := Ordinal.ToType.mk ⟨ν.ord, Cardinal.ord_lt_ord.mpr lt⟩
  obtain ⟨q, hq, le⟩ := cofinalU p
  refine ⟨⟨q, hq⟩, ?_⟩
  have le' := Ordinal.ToType.mk.symm.monotone le
  have leOrd : ν.ord ≤ (q : Ordinal) := by
    have h : (p : Ordinal) ≤ (q : Ordinal) := le'
    simpa [p] using h
  exact Cardinal.ord_le.mp leOrd

/-- An ordinal exponent smaller in cardinality than the test arity gives
an obstruction to covers modulo smaller sets without a cardinal-power estimate. -/
theorem no_cover_at_short_exponent {label : Cardinal.{u}} (regular : label.IsRegular)
    (unc : ℵ₀ < label) (more : κ.ord.cof < label) (short : label < κ)
    (ξ : Ordinal.{u}) (exponentShort : ξ.card < label) {width : Cardinal.{u}}
    (widthLe : width ≤ label) :
    ¬ OmissionProtection.HasCover (V := (κ.ord ^ ξ).ToType) label.ord.ToType width
      (κ.ord ^ ξ) := by
  classical
  by_cases nonzero : ξ = 0
  · subst ξ
    rintro ⟨pieces, small, omitted⟩
    let x : (κ.ord ^ (0 : Ordinal.{u})).ToType :=
      Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr (by rw [Ordinal.opow_zero]; exact zero_lt_one)⟩
    have misses (i : label.ord.ToType) : x ∉ pieces i := by
      have smallOne : inheritedType (pieces i) < 1 := by simpa only [Ordinal.opow_zero] using small i
      have emptyType : inheritedType (pieces i) = 0 := Order.lt_one_iff.mp smallOne
      have noPoints := Ordinal.type_eq_zero_iff_isEmpty.mp emptyType
      exact fun hx => noPoints.false ⟨x, hx⟩
    have allMiss : {i | x ∉ pieces i} = Set.univ := eq_univ_of_forall misses
    have tooFew := (omitted x).trans_le widthLe
    rw [allMiss, Cardinal.mk_univ, Cardinal.mk_ord_toType] at tooFew
    exact (lt_irrefl _) tooFew
  let _ : Fact (ℵ₀ < label) := ⟨unc⟩
  let I := cardinalIdeal regular
  have infκ : ℵ₀ ≤ κ := unc.le.trans short.le
  obtain ⟨U, _, cardU, cofinalBounds⟩ := cofinal_ord_bounds κ
  let bounds (s : U) : Cardinal := (s.val : Ordinal).card
  have belowκ (s : U) : bounds s < κ := Cardinal.lt_ord.mp s.val.toOrd.property
  rintro ⟨pieces, small, omitted⟩
  let r (i : label.ord.ToType) : ξ.ToType := Ordinal.ToType.mk
    ⟨Ordinal.log κ.ord (inheritedType (pieces i)), Ordinal.lt_log_of_lt_opow nonzero (small i)⟩
  have live (x : (κ.ord ^ ξ).ToType) : I.small {i | x ∉ pieces i} := by
    change #{i | x ∉ pieces i} < label
    exact (omitted x).trans_le widthLe
  have labels : #label.ord.ToType < κ := by simpa only [Cardinal.mk_ord_toType] using short
  have lower := actual_cover_rank infκ labels bounds (cardU.symm ▸ more)
    belowκ cofinalBounds ξ ξ I pieces live r (fun i => by simp [r])
  exact (rank_lt_of_short_ordinal I exponentShort r).not_ge lower

/-- The arithmetic-free positive power range from a short test arity. -/
theorem short_exponent_partition {label : Cardinal.{u}} (regular : label.IsRegular)
    (unccof : ℵ₀ < κ.ord.cof) (more : κ.ord.cof < label) (short : label < κ)
    (ξ : Ordinal.{u}) (nonzero : ξ ≠ 0) (exponentShort : ξ.card < label) :
    Partition (κ.ord ^ ξ) := by
  let η := ξ - 1
  have split : 1 + η = ξ := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr nonzero)
  have smaller : η.card < label :=
    (Ordinal.card_le_card (Ordinal.sub_le_self ξ 1)).trans_lt exponentShort
  rw [← split, Ordinal.opow_one_add]
  exact ParallelAntichains.ordinal_partition_of_no_cover (I := label.ord.ToType) unccof
    (by simpa only [Cardinal.mk_ord_toType] using short.le) (κ.ord ^ η)
    (no_cover_at_short_exponent regular (unccof.trans more) more short η smaller
      (unccof.trans more).le)

/-- At the singular endpoint there is no cofinite smaller-piece cover
with a regular label cardinal above the base cofinality, under the
indicated bound on cardinal exponentiation. -/
theorem no_cover_at_singular_endpoint {label : Cardinal.{u}} (regular : label.IsRegular)
    (unccof : ℵ₀ < κ.ord.cof) (more : κ.ord.cof < label) (short : label < κ)
    (powers : ∀ ν : Cardinal.{u}, ν < κ → ν ^ label < κ) :
    ¬ OmissionProtection.HasCover (V := (κ.ord ^ κ.ord).ToType) label.ord.ToType ℵ₀
      (κ.ord ^ κ.ord) := by
  classical
  let hlabel : Fact (ℵ₀ < label) := ⟨unccof.trans more⟩
  let X := label.ord.ToType
  have cardX : #X = label := Cardinal.mk_ord_toType _
  let I : CompleteIdeal X label := cardinalIdeal regular
  have infκ : ℵ₀ ≤ κ := unccof.le.trans (Ordinal.cof_ord_le κ)
  have basePos : 0 < κ.ord := zero_lt_one.trans (one_lt_base infκ)
  have baseLimit : Order.IsSuccLimit κ.ord :=
    Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans unccof)
  obtain ⟨U, cofinalU, cardU, cofinalBounds⟩ := cofinal_ord_bounds κ
  let bounds (s : U) : Cardinal := ((s.val : κ.ord.ToType) : Ordinal).card
  have belowκ (s : U) : bounds s < κ := Cardinal.lt_ord.mp s.val.toOrd.property
  rintro ⟨pieces, small, omitted⟩
  let ex (i : X) : Ordinal := Ordinal.log κ.ord (inheritedType (pieces i))
  have exLt (i : X) : ex i < κ.ord := Ordinal.lt_log_of_lt_opow basePos.ne' (small i)
  have bound (i : X) : ∃ s : U, ex i ≤ (s.val : Ordinal) := by
    let p := Ordinal.ToType.mk ⟨ex i, exLt i⟩
    obtain ⟨q, hq, le⟩ := cofinalU p
    have le' : (p : Ordinal) ≤ (q : Ordinal) := Ordinal.ToType.mk.symm.monotone le
    exact ⟨⟨q, hq⟩, by simpa [p] using le'⟩
  choose color colorBound using bound
  let f (i : X) := Ordinal.ToType.mk ⟨ex i, exLt i⟩
  obtain ⟨s, positive, _⟩ := rank_preserving_fiber I (cardU ▸ more) color f
  let A : Set X := {i | color i = s}
  let I' := restrict I A positive
  let b := Order.succ (s.val : Ordinal)
  let val (i : X) : Ordinal := if i ∈ A then ex i else 0
  have val_lt (i : X) : val i < b := by
    by_cases hi : i ∈ A
    · have eq : color i = s := hi
      simpa only [val, if_pos hi, b, Order.lt_succ_iff] using (eq ▸ colorBound i)
    · simpa only [val, if_neg hi, b, Order.lt_succ_iff] using
        (zero_le : 0 ≤ (s.val : Ordinal))
  -- Empty the pieces outside the concentrated positive class.
  let S (i : X) := if i ∈ A then pieces i else ∅
  have live (x : (κ.ord ^ κ.ord).ToType) : I'.small {i | x ∉ S i} := by
    have smallOmissions : I.small {i | x ∉ pieces i} := by
      change #{i | x ∉ pieces i} < label
      exact (omitted x).trans (unccof.trans more)
    apply I.downward (B := {i | x ∉ pieces i}) ?_ smallOmissions
    intro i hi
    exact fun hit => hi.1 (by simpa only [S, if_pos hi.2] using hit)
  let r (i : X) := Ordinal.ToType.mk ⟨val i, val_lt i⟩
  have cap (i : X) : Ordinal.log κ.ord (inheritedType (S i)) ≤ (r i : Ordinal) := by
    by_cases hi : i ∈ A
    · simp [S, hi, r, val, ex]
    · have emptyType : inheritedType (∅ : Set (κ.ord ^ κ.ord).ToType) = 0 :=
        Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance
      rw [show S i = ∅ by simp only [S, if_neg hi], emptyType, Ordinal.log_zero_right]
      exact zero_le
  have lower := actual_cover_rank infκ (cardX.symm ▸ short) bounds (cardU.symm ▸ more)
    belowκ cofinalBounds κ.ord b I' S live r cap
  have smallB : b.card < κ := Cardinal.lt_ord.mp (baseLimit.succ_lt s.val.toOrd.property)
  have smallSpace : #(X → b.ToType) < κ := by
    simpa [Cardinal.mk_arrow, cardX, Cardinal.mk_toType] using powers b.card smallB
  have upper : rank I' r < κ.ord := Cardinal.lt_ord.mpr ((rank_card_le I' r).trans_lt smallSpace)
  exact upper.not_ge lower

/-- A graph-level endpoint theorem, including the supplied no-cover
calculation. The power bound is in cardinal arithmetic. -/
theorem singular_endpoint_partition {label : Cardinal.{u}} (regular : label.IsRegular)
    (unccof : ℵ₀ < κ.ord.cof) (more : κ.ord.cof < label) (short : label < κ)
    (powers : ∀ ν : Cardinal.{u}, ν < κ → ν ^ label < κ) :
    Partition (κ.ord ^ κ.ord) := by
  have absorb : (1 : Ordinal) + κ.ord = κ.ord :=
    Ordinal.add_eq_right_iff_mul_omega0_le.mpr (by
      rw [one_mul, ← Cardinal.ord_aleph0]
      exact Cardinal.ord_le_ord.mpr (unccof.le.trans (Ordinal.cof_ord_le κ)))
  have eq : κ.ord * κ.ord ^ κ.ord = κ.ord ^ κ.ord := by
    rw [← Ordinal.opow_one_add, absorb]
  exact eq ▸ ParallelAntichains.ordinal_partition_of_no_cover (I := label.ord.ToType) unccof
    (by simpa only [Cardinal.mk_ord_toType] using short.le) (κ.ord ^ κ.ord)
    (no_cover_at_singular_endpoint regular unccof more short powers)

end Erdos601.OrdinalCoverDescent

#print axioms Erdos601.OrdinalCoverDescent.actual_cover_rank
#print axioms Erdos601.OrdinalCoverDescent.actual_cover_rank_of_regular_base
#print axioms Erdos601.OrdinalCoverDescent.no_cover_at_short_exponent
#print axioms Erdos601.OrdinalCoverDescent.short_exponent_partition
#print axioms Erdos601.OrdinalCoverDescent.no_cover_at_singular_endpoint
#print axioms Erdos601.OrdinalCoverDescent.singular_endpoint_partition
