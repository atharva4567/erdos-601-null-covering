import Erdos601NullCovering
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
The Milner–Rado decomposition used in the higher-cardinal covering argument.
The deduction from a diamond sequence remains in the research notes.
-/

namespace Erdos601.HigherThreshold

open Set Ordinal Cardinal Order
open scoped Ordinal Cardinal

universe u

private theorem boundedColour_of_fibres
    {V I : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder I] [WellFoundedLT I]
    (b : V → I) (hb : Monotone b) (κ : Ordinal.{u}) (hI : typeLT I ≤ κ)
    (h : ∀ i, ∃ c : {v // b v = i} → ℕ,
      ∀ n, inheritedType {v | c v = n} ≤ κ ^ ((n + 1 : ℕ) : Ordinal.{u})) :
    ∃ c : V → ℕ, ∀ n, inheritedType {v | c v = n} ≤ κ ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
  classical
  choose c hc using h
  let colour (v : V) : ℕ := c (b v) ⟨v, rfl⟩ + 1
  refine ⟨colour, ?_⟩
  intro n
  cases n with
  | zero =>
    have hzero : {v | colour v = 0} = (∅ : Set V) := by
      ext v
      simp [colour]
    rw [hzero]
    simp [inheritedType]
  | succ n =>
    let a : Ordinal.{u} := κ ^ ((n + 1 : ℕ) : Ordinal.{u})
    let pieces (i : I) := {v : {v // b v = i} | c i v = n}
    have embedding (i : I) :
        Nonempty ((· < · : pieces i → pieces i → Prop) ↪r (· < · : a.ToType → a.ToType → Prop)) := by
      apply Ordinal.type_le_iff'.mp
      rw [Ordinal.type_toType]
      exact hc i n
    let e (i : I) := Classical.choice (embedding i)
    have hcolour (v : {v : V | colour v = n + 1}) :
        c (b v.1) ⟨v.1, rfl⟩ = n :=
      Nat.succ.inj v.2
    have localColour (v : {v : V | colour v = n + 1}) (i : I) (hi : b v.1 = i) :
        c i ⟨v.1, hi⟩ = n := by
      subst i
      exact hcolour v
    let coord (v : {v : V | colour v = n + 1}) (i : I) (hi : b v.1 = i) : a.ToType :=
      e i ⟨⟨v.1, hi⟩, localColour v i hi⟩
    have coord_eq (v : {v : V | colour v = n + 1}) (i : I) (hi : b v.1 = i) :
        coord v (b v.1) rfl = coord v i hi := by
      subst i
      rfl
    let f (v : {v : V | colour v = n + 1}) : I × a.ToType :=
      (b v.1, coord v (b v.1) rfl)
    calc
      inheritedType {v | colour v = n + 1}
          ≤ Ordinal.type (Prod.Lex (· < ·) (· < ·) :
              I × a.ToType → I × a.ToType → Prop) := by
            apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
            intro x y hxy
            rcases (hb hxy.le).lt_or_eq with hlt | heq
            · exact Prod.Lex.left _ _ hlt
            · have hlt' : coord x (b x.1) rfl < coord y (b x.1) heq.symm :=
                (e (b x.1)).map_rel_iff.mpr hxy
              have hf : f y = (b x.1, coord y (b x.1) heq.symm) := by
                dsimp only [f]
                exact Prod.ext heq.symm (coord_eq y (b x.1) heq.symm)
              rw [hf]
              exact Prod.Lex.right _ hlt'
      _ = a * typeLT I := by simp
      _ ≤ a * κ := mul_le_mul_right hI a
      _ = κ ^ ((n.succ + 1 : ℕ) : Ordinal.{u}) := by
        rw [Nat.succ_add, Nat.cast_succ, Ordinal.opow_add_one]

/-- The Milner–Rado decomposition for any well-order of cardinality at most `κ`.
Each natural-number colour has an ordinal bound given by a finite power. -/
theorem milnerRado (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    {V : Type u} [LinearOrder V] [WellFoundedLT V] (hV : #V ≤ κ) :
    ∃ c : V → ℕ, ∀ n, inheritedType {v | c v = n} ≤
      κ.ord ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
  classical
  suffices aux : ∀ o : Ordinal.{u}, ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W],
      typeLT W = o → #W ≤ κ → ∃ c : W → ℕ, ∀ n,
        inheritedType {v | c v = n} ≤ κ.ord ^ ((n + 1 : ℕ) : Ordinal.{u}) by
    exact aux _ V rfl hV
  intro o
  induction o using Ordinal.lt_wf.induction with
  | h o ih =>
    intro W _ _ hW hcard
    by_cases hsmall : o ≤ κ.ord
    · refine ⟨fun _ ↦ 0, ?_⟩
      intro n
      have hsub : inheritedType {v : W | (fun _ : W ↦ 0) v = n} ≤ o := by
        rw [← hW]
        exact Ordinal.type_set_le _
      refine hsub.trans (hsmall.trans ?_)
      have hω : ω ≤ κ.ord := by simpa only [Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr hκ
      have hκpos : 0 < κ.ord := Ordinal.omega0_pos.trans_le hω
      have hn : (1 : Ordinal.{u}) ≤ ((n + 1 : ℕ) : Ordinal.{u}) := by exact_mod_cast Nat.succ_pos n
      simpa only [Ordinal.opow_one] using Ordinal.opow_le_opow_right hκpos hn
    let e : W ≃o o.ToType :=
      OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (hW.trans (Ordinal.type_toType o).symm)).some
    let pos (x : W) : Ordinal.{u} := (e x : Ordinal.{u})
    have pos_lt (x : W) : pos x < o := (e x).toOrd.2
    have pos_mono : StrictMono pos := Ordinal.ToType.mk.symm.strictMono.comp e.strictMono
    have subBound (i : Ordinal.{u}) {A : Set W} (ha : ∀ x ∈ A, pos x < i) :
        inheritedType A ≤ i := by
      let f (x : A) := Ordinal.ToType.mk ⟨pos x.1, ha x.1 x.2⟩
      rw [← Ordinal.type_toType i]
      apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
      intro x y hxy
      exact Ordinal.ToType.mk.strictMono (pos_mono hxy)
    have typeBound {A : Set W} (ha : inheritedType A < o) :
        ∃ c : A → ℕ, ∀ n, inheritedType {v | c v = n} ≤
          κ.ord ^ ((n + 1 : ℕ) : Ordinal.{u}) :=
      ih _ ha A rfl ((Cardinal.mk_le_of_injective Subtype.val_injective).trans hcard)
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit o with hmin | ⟨d, rfl⟩ | hlim
    · exact (hsmall ((hmin (zero_le : (0 : Ordinal) ≤ o) : o ≤ 0).trans zero_le)).elim
    · let b0 (x : W) : Fin 2 := if pos x < d then 0 else 1
      have hb0 : Monotone b0 := by
        intro x y hxy
        by_cases hy : pos y < d
        · have hx := (pos_mono.monotone hxy).trans_lt hy
          simp [b0, hy, hx]
        · by_cases hx : pos x < d <;> simp [b0, hy, hx]
      let b (x : W) : ULift.{u} (Fin 2) := ⟨b0 x⟩
      have hb : Monotone b := fun _ _ hxy ↦ hb0 hxy
      have hω : ω ≤ κ.ord := by simpa only [Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr hκ
      apply boundedColour_of_fibres b hb κ.ord
      · have htwo : typeLT (ULift.{u} (Fin 2)) = 2 := by simp [Ordinal.type_fintype]
        rw [htwo]
        exact (Ordinal.natCast_lt_omega0 (2 : ℕ)).le.trans hω
      intro i
      apply typeBound
      rcases i with ⟨i⟩
      obtain hi | hi : i = 0 ∨ i = 1 := by omega
      · subst i
        apply (subBound d ?_).trans_lt (Order.lt_succ d)
        intro x hx
        have hx' : b0 x = 0 := congrArg ULift.down hx
        simpa [b0] using hx'
      · subst i
        let A := {x : W | b x = ULift.up (1 : Fin 2)}
        have atTop : ∀ x ∈ A, pos x = d := by
          intro x hx
          have hx' : b0 x = 1 := congrArg ULift.down hx
          have hl : d ≤ pos x := le_of_not_gt (by simpa [b0] using hx')
          exact hl.antisymm' (Order.lt_succ_iff.mp (pos_lt x))
        have : Subsingleton A := ⟨fun x y ↦ Subtype.ext
          (pos_mono.injective ((atTop x.1 x.2).trans (atTop y.1 y.2).symm))⟩
        have hA : inheritedType A ≤ 1 := by
          by_cases hnon : Nonempty A
          · have := hnon
            change typeLT A ≤ 1
            rw [Ordinal.type_eq_one_of_unique]
          · have : IsEmpty A := not_nonempty_iff.mp hnon
            change typeLT A ≤ 1
            rw [Ordinal.type_eq_zero_of_empty]
            exact zero_le
        have hOne : (1 : Ordinal.{u}) ≤ κ.ord := by
          simpa only [Nat.cast_one] using (Ordinal.natCast_lt_omega0 (1 : ℕ)).le.trans hω
        exact hA.trans_lt (hOne.trans_lt (lt_of_not_ge hsmall))
    · obtain ⟨g, hg⟩ := Ordinal.exists_isFundamentalSeq (o := o) rfl
      let I := o.cof.ord.ToType
      let g' (i : I) := (g i.toOrd).1
      have covers (x : W) : ∃ i : I, pos x ≤ g' i := by
        obtain ⟨z, ⟨i, rfl⟩, hi⟩ := hg.isCofinal_range ⟨pos x, pos_lt x⟩
        exact ⟨Ordinal.ToType.mk i, by
          change pos x ≤ (g i).1 at hi
          simpa [g'] using hi⟩
      let choices (x : W) : Set I := {i | pos x ≤ g' i}
      let hx (x : W) : (choices x).Nonempty := covers x
      let b (x : W) : I := wellFounded_lt.min (choices x) (hx x)
      have hbMem (x : W) : pos x ≤ g' (b x) :=
        wellFounded_lt.min_mem (choices x) (hx x)
      have hb : Monotone b := by
        intro x y hxy
        apply le_of_not_gt
        intro hlt
        exact (wellFounded_lt.not_lt_min (choices x)
          (show b y ∈ choices x from (pos_mono.monotone hxy).trans (hbMem y))) hlt
      apply boundedColour_of_fibres b hb κ.ord
      · rw [Ordinal.type_toType]
        exact Cardinal.ord_le_ord.mpr ((Ordinal.cof_le_card o).trans (by simpa [← hW] using hcard))
      intro i
      apply typeBound
      refine (subBound (Order.succ (g' i)) ?_).trans_lt (hlim.succ_lt (g i.toOrd).2)
      intro x hx'
      exact ((hbMem x).trans_eq (congrArg g' hx')).trans_lt (Order.lt_succ _)

end Erdos601.HigherThreshold

#print axioms Erdos601.HigherThreshold.milnerRado
