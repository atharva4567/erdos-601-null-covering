import Erdos601OrdinalCoverDescent

namespace Erdos601.CappedRealization

open Set Cardinal Ordinal
open scoped Cardinal Ordinal
open Erdos601.RankConcentration

universe u

/-- A cofinite indexed cover with an individual upper bound on each piece. -/
def HasCappedCover {X V : Type u} [LinearOrder V] [WellFoundedLT V]
    (cap : X → Ordinal.{u}) : Prop :=
  ∃ pieces : X → Set V, (∀ i, inheritedType (pieces i) ≤ cap i) ∧
    ∀ x, {i | x ∉ pieces i}.Finite

private theorem glue_cap {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {index cap : Ordinal.{u}} (block : V → index.ToType) (monotone : Monotone block)
    (piece : Set V) (bound : ∀ j, inheritedType {x | block x = j ∧ x ∈ piece} ≤ cap) :
    inheritedType piece ≤ cap * index := by
  classical
  let sectionAt (j : index.ToType) : Set V := {x | block x = j ∧ x ∈ piece}
  have embedding (j : index.ToType) : Nonempty (sectionAt j ↪o cap.ToType) := by
    have typeLe : typeLT (sectionAt j) ≤ typeLT cap.ToType :=
      (bound j).trans_eq (Ordinal.type_toType cap).symm
    let e := (Ordinal.type_le_iff'.mp typeLe).some
    exact ⟨OrderEmbedding.ofStrictMono e fun _ _ lt => e.map_rel_iff.mpr lt⟩
  let e (j : index.ToType) := (embedding j).some
  let f (x : piece) : index.ToType ×ₗ cap.ToType :=
    toLex (block x.val, e (block x.val) ⟨x.val, rfl, x.property⟩)
  have evalAt (x : piece) (j : index.ToType) (eq : block x.val = j) :
      f x = toLex (j, e j ⟨x.val, eq, x.property⟩) := by
    subst j
    rfl
  have strict : StrictMono f := by
    intro x y lt
    have le := monotone lt.le
    rcases le.lt_or_eq with earlier | same
    · exact Prod.Lex.lt_iff.mpr (Or.inl earlier)
    · change f x < f y
      rw [evalAt x (block y.val) same]
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, (e (block y.val)).strictMono lt⟩)
  have h := (OrderEmbedding.ofStrictMono f strict).ltEmbedding.ordinal_type_le
  change inheritedType piece ≤ Ordinal.type (Prod.Lex
    ((· < ·) : index.ToType → index.ToType → Prop)
    ((· < ·) : cap.ToType → cap.ToType → Prop)) at h
  rwa [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType] at h

/-- The ordered blocks used in the induction on a positive power. Each
block need only embed into a strictly earlier power. -/
structure PowerBlocks (base exponent : Ordinal.{u}) where
  index : Ordinal.{u}
  index_le : index ≤ base
  block : (base ^ exponent).ToType → index.ToType
  monotone : Monotone block
  previous : index.ToType → Ordinal.{u}
  earlier : ∀ j, previous j < exponent
  embed : ∀ j, {x // block x = j} ↪o (base ^ previous j).ToType

/-- Each actual ordinal power of positive exponent admits the decomposition
used by the cover induction. -/
theorem power_blocks {κ : Cardinal.{u}} (infinite : ℵ₀ ≤ κ) {ξ : Ordinal.{u}}
    (small : ξ.card ≤ κ) (nonzero : ξ ≠ 0) : Nonempty (PowerBlocks κ.ord ξ) := by
  classical
  have positive : 0 < κ.ord := by
    exact Ordinal.omega0_pos.trans_le (Cardinal.ord_aleph0 ▸ Cardinal.ord_le_ord.mpr infinite)
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit ξ with zero | ⟨a, rfl⟩ | limit
  · exact (nonzero (le_antisymm (zero (zero_le : 0 ≤ ξ)) zero_le)).elim
  · let W := κ.ord.ToType ×ₗ (κ.ord ^ a).ToType
    have htype : typeLT W = typeLT (κ.ord ^ Order.succ a).ToType := by
      change Ordinal.type (Prod.Lex ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)
        ((· < ·) : (κ.ord ^ a).ToType → (κ.ord ^ a).ToType → Prop)) = _
      rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType,
        Ordinal.type_toType, Ordinal.opow_succ]
    let e : (κ.ord ^ Order.succ a).ToType ≃o W :=
      OrderIso.ofRelIsoLT (Ordinal.type_eq.mp htype.symm).some
    let block (x : (κ.ord ^ Order.succ a).ToType) := (ofLex (e x)).1
    refine ⟨⟨κ.ord, le_rfl, block, ?_, fun _ => a, fun _ => Order.lt_succ a, ?_⟩⟩
    · intro x y le
      have cmp := e.monotone le
      rcases cmp.lt_or_eq with lt | eq
      · rcases Prod.Lex.lt_iff.mp lt with earlier | ⟨same, _⟩
        · exact earlier.le
        · exact same.le
      · exact (congrArg (fun z : W => (ofLex z).1) eq).le
    · intro j
      refine OrderEmbedding.ofStrictMono (fun x => (ofLex (e x.val)).2) ?_
      intro x y lt
      rcases Prod.Lex.lt_iff.mp (e.strictMono lt) with earlier | ⟨_, inside⟩
      · exact (earlier.ne (x.property.trans y.property.symm)).elim
      · exact inside
  · obtain ⟨U, cofinalU, typeU⟩ := Ordinal.exists_ord_cof_eq ξ.ToType
    let index := ξ.cof.ord
    have htype : typeLT U = typeLT index.ToType := by
      rw [typeU, Ordinal.type_toType, Ordinal.cof_toType]
    let e : index.ToType ≃o U :=
      OrderIso.ofRelIsoLT (Ordinal.type_eq.mp htype.symm).some
    let previous (j : index.ToType) : Ordinal := (e j).val
    have earlier (j : index.ToType) : previous j < ξ := (e j).val.toOrd.property
    let choices (x : (κ.ord ^ ξ).ToType) := {j : index.ToType | (x : Ordinal) < κ.ord ^ previous j}
    have available (x : (κ.ord ^ ξ).ToType) : (choices x).Nonempty := by
      have lt : (x : Ordinal) < κ.ord ^ ξ := x.toOrd.property
      obtain ⟨⟨a, smallA⟩, before⟩ :=
        Ordinal.lt_iSup_iff.mp (lt.trans_eq (Ordinal.opow_limit positive.ne' limit))
      let y : ξ.ToType := Ordinal.ToType.mk ⟨a, smallA⟩
      obtain ⟨z, hz, le⟩ := cofinalU y
      refine ⟨e.symm ⟨z, hz⟩, ?_⟩
      have step : a ≤ previous (e.symm ⟨z, hz⟩) := by
        have h : (y : Ordinal) ≤ (z : Ordinal) := Ordinal.ToType.mk.symm.monotone le
        have eq : (y : Ordinal) = a := congrArg Subtype.val
          (Ordinal.ToType.mk.symm_apply_apply (⟨a, smallA⟩ : Set.Iio ξ))
        simpa only [eq, previous, OrderIso.apply_symm_apply] using h
      exact before.trans_le (Ordinal.opow_le_opow_right positive step)
    let block (x : (κ.ord ^ ξ).ToType) := wellFounded_lt.min (choices x) (available x)
    have spec (x : (κ.ord ^ ξ).ToType) : block x ∈ choices x :=
      wellFounded_lt.min_mem _ (available x)
    refine ⟨⟨index, Cardinal.ord_le_ord.mpr ((Ordinal.cof_le_card ξ).trans small),
      block, ?_, previous, earlier, ?_⟩⟩
    · intro x y le
      have values : (x : Ordinal) ≤ (y : Ordinal) := Ordinal.ToType.mk.symm.monotone le
      have hit : block y ∈ choices x := values.trans_lt (spec y)
      exact le_of_not_gt (wellFounded_lt.not_lt_min _ hit)
    · intro j
      have fits (x : {x // block x = j}) : (x.val : Ordinal) < κ.ord ^ previous j := by
        have h : (x.val : Ordinal) < κ.ord ^ previous (block x.val) := spec x.val
        simpa only [x.property] using h
      refine OrderEmbedding.ofStrictMono
        (fun x => Ordinal.ToType.mk ⟨(x.val : Ordinal), fits x⟩) ?_
      intro x y lt
      apply Ordinal.ToType.mk.strictMono
      exact Ordinal.ToType.mk.symm.strictMono lt

/-- An ideal rank strictly above the target gives a cofinite cover when
null families have covers at the stated individual padding bounds. -/
theorem realize {X : Type u} {η : Cardinal.{u}} [Fact (ℵ₀ < η)]
    (I : CompleteIdeal X η) {base bound target : Ordinal.{u}} (positive : 0 < base)
    (decompose : ∀ ξ ≤ target, ξ ≠ 0 → Nonempty (PowerBlocks base ξ))
    (padding backupCap : X → Ordinal.{u})
    (pad : ∀ i, Order.succ (backupCap i) ≤ padding i)
    (backup : ∀ (E : Set X), I.small E → ∀ ξ ≤ target,
      HasCappedCover (V := (base ^ ξ).ToType) (fun i : E => base ^ backupCap i.val))
    (ξ : Ordinal.{u}) (below : ξ ≤ target) (p : X → bound.ToType) (high : ξ < rank I p) :
    HasCappedCover (V := (base ^ ξ).ToType) (fun i => base ^ (padding i + (p i : Ordinal))) := by
  classical
  revert p
  induction ξ using Ordinal.lt_wf.induction with
  | h ξ ih =>
    intro p high
    by_cases zero : ξ = 0
    · subst ξ
      refine ⟨fun _ => univ, ?_, fun _ => by simp⟩
      intro i
      have full : inheritedType (univ : Set (base ^ (0 : Ordinal)).ToType) = 1 := by
        exact OrderIso.Set.univ.ordinalType_congr.trans (by rw [Ordinal.type_toType, Ordinal.opow_zero])
      rw [full]
      exact Order.one_le_iff_ne_zero.mpr (Ordinal.opow_ne_zero _ positive.ne')
    · let B := (decompose ξ below zero).some
      change ξ < IsWellFounded.rank (Below I) p at high
      rw [IsWellFounded.rank_eq (Below I) p, Ordinal.lt_iSup_iff] at high
      obtain ⟨⟨q, desc⟩, large⟩ := high
      have prior : ξ ≤ rank I q := Order.lt_succ_iff.mp large
      let E : Set X := {i | ¬ q i < p i}
      have goodCover (j : B.index.ToType) := ih (B.previous j) (B.earlier j)
        ((B.earlier j).le.trans below) q ((B.earlier j).trans_le prior)
      choose regular regularCap regularCover using goodCover
      have repair (j : B.index.ToType) := backup E desc (B.previous j)
        ((B.earlier j).le.trans below)
      choose exceptional exceptionalCap exceptionalCover using repair
      let part (j : B.index.ToType) (i : X) : Set (base ^ B.previous j).ToType :=
        if h : i ∈ E then exceptional j ⟨i, h⟩ else regular j i
      let pieces (i : X) : Set (base ^ ξ).ToType :=
        {x | B.embed (B.block x) ⟨x, rfl⟩ ∈ part (B.block x) i}
      refine ⟨pieces, ?_, ?_⟩
      · intro i
        let cap := if i ∈ E then base ^ backupCap i else base ^ (padding i + (q i : Ordinal))
        have located (x : (base ^ ξ).ToType) (j : B.index.ToType) (eq : B.block x = j) :
            x ∈ pieces i ↔ B.embed j ⟨x, eq⟩ ∈ part j i := by
          subst j
          rfl
        have sectionBound (j : B.index.ToType) :
            inheritedType {x | B.block x = j ∧ x ∈ pieces i} ≤ cap := by
          let e : {x | B.block x = j ∧ x ∈ pieces i} ↪o part j i :=
            OrderEmbedding.ofStrictMono
              (fun x => ⟨B.embed j ⟨x.val, x.property.1⟩,
                (located x.val j x.property.1).mp x.property.2⟩)
              (fun _ _ lt => (B.embed j).strictMono lt)
          apply e.ltEmbedding.ordinal_type_le.trans
          change inheritedType (part j i) ≤ cap
          by_cases hit : i ∈ E
          · simpa only [cap, if_pos hit, part, dif_pos hit] using exceptionalCap j ⟨i, hit⟩
          · simpa only [cap, if_neg hit, part, dif_neg hit] using regularCap j i
        have glued := (glue_cap B.block B.monotone (pieces i) sectionBound).trans
          (mul_le_mul_right B.index_le cap)
        by_cases hit : i ∈ E
        · have expLe : Order.succ (backupCap i) ≤ padding i + (p i : Ordinal) :=
            (pad i).trans le_self_add
          have final : base ^ backupCap i * base ≤ base ^ (padding i + (p i : Ordinal)) := by
            rw [← Ordinal.opow_succ]
            exact Ordinal.opow_le_opow_right positive expLe
          exact glued.trans (by simpa only [cap, if_pos hit] using final)
        · have strict : q i < p i := not_not.mp hit
          have valLt : (q i : Ordinal) < (p i : Ordinal) :=
            (Ordinal.ToType.mk (o := bound)).symm.strictMono strict
          have expLe : Order.succ (padding i + (q i : Ordinal)) ≤ padding i + (p i : Ordinal) :=
            Order.succ_le_of_lt ((Ordinal.isNormal_add_right (padding i)).strictMono valLt)
          have final : base ^ (padding i + (q i : Ordinal)) * base ≤
              base ^ (padding i + (p i : Ordinal)) := by
            rw [← Ordinal.opow_succ]
            exact Ordinal.opow_le_opow_right positive expLe
          exact glued.trans (by simpa only [cap, if_neg hit] using final)
      · intro x
        let j := B.block x
        let y := B.embed j ⟨x, rfl⟩
        have badExceptional := (exceptionalCover j y).image (fun i : E => i.val)
        apply ((regularCover j y).union badExceptional).subset
        intro i absent
        change y ∉ part j i at absent
        by_cases hit : i ∈ E
        · exact Or.inr ⟨⟨i, hit⟩, by simpa only [mem_ofPred_eq, part, dif_pos hit] using absent, rfl⟩
        · exact Or.inl (by simpa only [mem_ofPred_eq, part, dif_neg hit] using absent)

/-- Variable padding on the actual ordinal power at a cardinal base. -/
theorem realize_power {X : Type u} {η κ : Cardinal.{u}} [Fact (ℵ₀ < η)]
    (I : CompleteIdeal X η) (infinite : ℵ₀ ≤ κ) {bound target : Ordinal.{u}}
    (small : target.card ≤ κ) (padding backupCap : X → Ordinal.{u})
    (pad : ∀ i, Order.succ (backupCap i) ≤ padding i)
    (backup : ∀ (E : Set X), I.small E → ∀ ξ ≤ target,
      HasCappedCover (V := (κ.ord ^ ξ).ToType) (fun i : E => κ.ord ^ backupCap i.val))
    (p : X → bound.ToType) (high : target < rank I p) :
    HasCappedCover (V := (κ.ord ^ target).ToType)
      (fun i => κ.ord ^ (padding i + (p i : Ordinal))) := by
  have positive := Ordinal.omega0_pos.trans_le (Cardinal.ord_aleph0 ▸ Cardinal.ord_le_ord.mpr infinite)
  exact realize I positive
    (fun ξ le nonzero => power_blocks infinite ((Ordinal.card_le_card le).trans small) nonzero)
    padding backupCap pad backup target le_rfl p high

end Erdos601.CappedRealization

#print axioms Erdos601.CappedRealization.power_blocks
#print axioms Erdos601.CappedRealization.realize
#print axioms Erdos601.CappedRealization.realize_power
