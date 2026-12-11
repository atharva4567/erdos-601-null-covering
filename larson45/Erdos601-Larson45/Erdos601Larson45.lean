import Erdos601OrdinalCoverDescent

namespace Erdos601.RankConcentration

open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u

variable {X : Type u} {η : Cardinal.{u}} [Fact (ℵ₀ < η)]

/-- Cardinal bound via the realized initial segment of ranks; same argument as
    the private lemma in Erdos601OrdinalCoverDescent. -/
theorem profileRank_card_le {L : Type u} [LinearOrder L] [WellFoundedLT L]
    (I : CompleteIdeal X η) (r : X → L) :
    (rank I r).card ≤ #(X → L) := by
  classical
  rw [← Cardinal.mk_toType]
  have labels (a : (rank I r).ToType) : ∃ f : X → L, rank I f = (a : Ordinal) :=
    IsWellFounded.mem_range_rank_of_le (r := Below I) a.toOrd.property.le
  choose f h using labels
  apply Cardinal.mk_le_of_injective (f := f)
  intro a b eq
  apply Ordinal.ToType.mk.symm.injective
  exact Subtype.ext ((h a).symm.trans ((congrArg (rank I) eq).trans (h b)))

noncomputable def profileHeight (I : CompleteIdeal X η) (b : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ f : X → b.ToType, Order.succ (rank I f)

theorem rank_lt_profileHeight (I : CompleteIdeal X η) {b : Ordinal.{u}}
    (f : X → b.ToType) : rank I f < profileHeight I b :=
  (Order.lt_succ _).trans_le (Ordinal.le_iSup _ f)

theorem profileHeight_lt_succ_ord (I : CompleteIdeal X η) {κ : Cardinal.{u}}
    (inf : ℵ₀ ≤ κ) (powers : κ ^ #X = κ)
    {b : Ordinal.{u}} (hb : b < (Order.succ κ).ord) :
    profileHeight I b < (Order.succ κ).ord := by
  have cardB : b.card ≤ κ := Cardinal.card_le_iff.mpr hb
  have small : #(X → b.ToType) ≤ κ := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_toType, ← powers]
    exact Cardinal.power_le_power_right cardB
  have hc : #(X → b.ToType) < ((Order.succ κ).ord).cof := by
    rw [(Cardinal.isRegular_succ inf).cof_ord]
    exact small.trans_lt (Order.lt_succ _)
  unfold profileHeight
  refine Ordinal.iSup_lt_of_lt_cof hc (fun f => Cardinal.card_le_iff.mp ?_)
  rw [Order.succ_eq_add_one, Ordinal.card_add_one]
  calc
    (rank I f).card + 1 ≤ κ + 1 :=
      add_le_add_left ((profileRank_card_le I f).trans small) _
    _ = κ := Cardinal.add_one_eq inf

theorem profileHeight_succ_lt_succ_ord (I : CompleteIdeal X η) {κ : Cardinal.{u}}
    (inf : ℵ₀ ≤ κ) (powers : κ ^ #X = κ)
    {b : Ordinal.{u}} (hb : b < (Order.succ κ).ord) :
    profileHeight I (Order.succ b) < (Order.succ κ).ord := by
  apply profileHeight_lt_succ_ord I inf powers
  apply Cardinal.card_le_iff.mp
  rw [Order.succ_eq_add_one, Ordinal.card_add_one]
  exact (add_le_add_left (Cardinal.card_le_iff.mpr hb) 1).trans_eq (Cardinal.add_one_eq inf)

theorem rank_le_orderEmbedding {A B : Type u} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder B] [WellFoundedLT B] (I : CompleteIdeal X η) (e : A ↪o B)
    (f : X → A) : rank I f ≤ rank I (e ∘ f) := by
  refine (below_wellFounded (L := A) I).induction
    (C := fun g => rank I g ≤ rank I (e ∘ g)) f ?_
  intro g ih
  conv_lhs => unfold rank; rw [IsWellFounded.rank_eq]
  apply Ordinal.iSup_le
  intro v
  apply Order.succ_le_of_lt
  refine (ih v.1 v.2).trans_lt ?_
  apply IsWellFounded.rank_lt_of_rel (r := Below I)
  simpa only [Below, Function.comp_apply, OrderEmbedding.lt_iff_lt] using v.2

theorem profileHeight_mono (I : CompleteIdeal X η) : Monotone (profileHeight I) := by
  intro a b hab
  let e : a.ToType ↪o b.ToType := Ordinal.ToType.mk.symm.toOrderEmbedding.trans
    ((OrderEmbedding.ofStrictMono
      (f := fun x : Set.Iio a => (⟨x.1, x.2.trans_le hab⟩ : Set.Iio b))
      (fun _ _ h => h)).trans Ordinal.ToType.mk.toOrderEmbedding)
  apply Ordinal.iSup_le
  intro f
  exact (Order.succ_le_succ (rank_le_orderEmbedding I e f)).trans (Ordinal.le_iSup _ (e ∘ f))

#print axioms rank_lt_profileHeight
#print axioms profileHeight_lt_succ_ord
#print axioms profileHeight_mono
#print axioms profileHeight_succ_lt_succ_ord

end Erdos601.RankConcentration

namespace Erdos601.IsolatedAudit
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
open Erdos601.RankConcentration
universe u

def smallIdeal {X : Type u} {μ : Cardinal.{u}} (reg : μ.IsRegular)
    (size : #X = μ) : CompleteIdeal X μ where
  small A := #A < μ
  downward := by
    intro A B h h'
    exact (Cardinal.mk_le_mk_of_subset h).trans_lt h'
  proper := by simp only [Cardinal.mk_univ, size, lt_irrefl, not_false_eq_true]
  union_lt h A hA := (Cardinal.card_iUnion_lt_iff_forall_of_isRegular reg h).mpr hA

theorem noCoverOfBoundedRanks {κ μ : Cardinal.{u}} [Fact (ℵ₀ < μ)]
    (regκ : κ.IsRegular) (regμ : μ.IsRegular) (short : μ < κ)
    (d : Ordinal.{u}) (hd : d ≠ 0) (b : ℕ → Ordinal.{u})
    (cof : ∀ a < d, ∃ n, a < b n)
    (height : ∀ n (f : μ.ord.ToType → (b n).ToType),
      rank (smallIdeal regμ (Cardinal.mk_ord_toType μ)) f < d)
    {width : Cardinal.{u}} (w : width ≤ μ) :
    ¬ OmissionProtection.HasCover (V := (κ.ord ^ d).ToType) μ.ord.ToType width (κ.ord ^ d) := by
  classical
  rintro ⟨pieces, smaller, covers⟩
  let X := μ.ord.ToType
  let I : CompleteIdeal X μ := smallIdeal regμ (Cardinal.mk_ord_toType μ)
  let ex (i : X) := Ordinal.log κ.ord (inheritedType (pieces i))
  have below (i : X) : ex i < d := Ordinal.lt_log_of_lt_opow hd (smaller i)
  choose color hc using fun i : X => cof (ex i) (below i)
  let C (n : ULift.{u} ℕ) : Set X := {i | color i = n.down}
  have many : ∃ n, μ ≤ #(C n) := by
    by_contra! h
    have allSmall := (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regμ
      (show #(ULift.{u} ℕ) < μ by simpa using (Fact.out : ℵ₀ < μ))).mpr h
    have covC : (⋃ n, C n) = Set.univ := eq_univ_of_forall fun i =>
      mem_iUnion.mpr ⟨⟨color i⟩, rfl⟩
    rw [covC, Cardinal.mk_univ, Cardinal.mk_ord_toType] at allSmall
    exact (lt_irrefl _) allSmall
  obtain ⟨n, hn⟩ := many
  have le' : #X ≤ #(C n) := (Cardinal.mk_ord_toType μ).trans_le hn
  obtain ⟨emb⟩ := (Cardinal.le_def X (C n)).mp le'
  let ix (j : X) : X := (emb j).val
  have inj : Function.Injective ix := fun a b e => emb.injective (Subtype.ext e)
  let S (j : X) := pieces (ix j)
  have live (x : (κ.ord ^ d).ToType) : I.small {j | x ∉ S j} := by
    let g : {j | x ∉ S j} → {i | x ∉ pieces i} := fun j => ⟨ix j.val, j.property⟩
    have ginj : Function.Injective g := fun a b e =>
      Subtype.ext (inj (congrArg (fun t : {i | x ∉ pieces i} => t.val) e))
    exact (Cardinal.mk_le_of_injective ginj).trans_lt ((covers x).trans_le w)
  have bn (j : X) : ex (ix j) < b n.down := by
    have same : color (ix j) = n.down := (emb j).property
    rw [← same]
    exact hc (ix j)
  let r (j : X) : (b n.down).ToType := Ordinal.ToType.mk ⟨ex (ix j), bn j⟩
  have low := OrdinalCoverDescent.actual_cover_rank_of_regular_base regκ
    ((Cardinal.mk_ord_toType μ).trans_lt short) d (b n.down) I S live r
    (fun j => by simp [r, S, ex])
  exact (height n.down r).not_ge low

end Erdos601.IsolatedAudit
#print axioms Erdos601.IsolatedAudit.noCoverOfBoundedRanks

noncomputable section
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
namespace Erdos601.Larson45
universe u

private theorem alephOne_lt_alephTwo : ℵ₁ < ℵ_ (2 : Ordinal.{u}) := by
  exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
private theorem alephTwo_succ_ord : (Order.succ (ℵ_ (2 : Ordinal.{u}))).ord = ω_ (3 : Ordinal.{u}) := by
  rw [Cardinal.succ_aleph, Cardinal.ord_aleph]
  norm_num
private theorem alephOne_regular : (ℵ₁ : Cardinal.{u}).IsRegular := by
  rw [← Cardinal.succ_aleph0]
  exact Cardinal.isRegular_succ le_rfl
private theorem alephTwo_regular : (ℵ_ (2 : Ordinal.{u})).IsRegular := by
  have e : Order.succ (ℵ₁ : Cardinal.{u}) = ℵ_ (2 : Ordinal.{u}) := by
    rw [Cardinal.succ_aleph]
    norm_num
  rw [← e]
  exact Cardinal.isRegular_succ Cardinal.aleph0_lt_aleph_one.le

private theorem kappa_pow_alephOne {κ : Cardinal.{u}} (h : (2 : Cardinal) ^ ℵ₁ = κ) :
    κ ^ ℵ₁ = κ := by
  calc
    κ ^ ℵ₁ = (2 : Cardinal) ^ (ℵ₁ * ℵ₁) := by rw [Cardinal.power_mul, h]
    _ = κ := by rw [Cardinal.mul_eq_self Cardinal.aleph0_lt_aleph_one.le, h]

private theorem power_below_succ_ord (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ)
    {β : Ordinal.{u}} (hb : β < (Order.succ κ).ord) :
    κ.ord ^ β < (Order.succ κ).ord := by
  have base : ω ≤ κ.ord := by
    rw [← Cardinal.ord_aleph0]
    exact Cardinal.ord_le_ord.mpr inf
  have cardβ : β.card ≤ κ := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hb)
  apply Cardinal.lt_ord.mpr
  exact (Ordinal.card_opow_le_of_omega0_le_left base β).trans_lt
    ((max_le (Cardinal.card_ord κ).le cardβ).trans_lt (Order.lt_succ κ))

private theorem absorb_base_power (κ : Cardinal.{u}) {b : Ordinal.{u}} (hb : ω ≤ b) :
    κ.ord * κ.ord ^ b = κ.ord ^ b := by
  rw [← Ordinal.opow_one_add]
  have h : (1 : Ordinal.{u}) + b = b :=
    Ordinal.add_eq_right_iff_mul_omega0_le.mpr (by simpa only [one_mul] using hb)
  rw [h]

private theorem larson_lower_exponent_lt : ω_ (1 : Ordinal.{u}) + 2 < ω_ (3 : Ordinal.{u}) := by
  let κ : Cardinal.{u} := ℵ_ (2 : Ordinal.{u})
  have inf : ℵ₀ ≤ κ :=
    Cardinal.aleph0_lt_aleph_one.le.trans alephOne_lt_alephTwo.le
  have cof : (ω_ (3 : Ordinal.{u})).cof = Order.succ κ := by
    rw [← alephTwo_succ_ord]
    exact (Cardinal.isRegular_succ inf).cof_ord
  have lim : Order.IsSuccLimit (ω_ (3 : Ordinal.{u})) :=
    Ordinal.one_lt_cof_iff.mp (by
      rw [cof]
      exact Cardinal.one_lt_aleph0.trans (inf.trans_lt (Order.lt_succ κ)))
  have start : ω_ (1 : Ordinal.{u}) < ω_ (3 : Ordinal.{u}) :=
    Ordinal.omega_lt_omega.mpr (by norm_num)
  simpa only [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]
    using lim.succ_lt (lim.succ_lt start)



open Erdos601.RankConcentration

-- Common wrapper taking the no-cover theorem and the rank-closed exponent.
theorem partition_at_witness {d : Ordinal.{u}}
    (lo : ω_ (1 : Ordinal.{u}) + 2 < d) (hi : d < ω_ (3 : Ordinal.{u}))
    (noCover : ¬ OmissionProtection.HasCover
      (V := ((ℵ_ (2 : Ordinal.{u})).ord ^ d).ToType)
      (ℵ₁ : Cardinal.{u}).ord.ToType ℵ₀ ((ℵ_ (2 : Ordinal.{u})).ord ^ d)) :
    ∃ α : Ordinal.{u}, (ω_ (2 : Ordinal.{u})) ^ (ω_ (1 : Ordinal.{u}) + 2) < α ∧
      α < ω_ (3 : Ordinal.{u}) ∧ Partition α := by
  let κ : Cardinal.{u} := ℵ_ (2 : Ordinal.{u})
  have κord : κ.ord = ω_ (2 : Ordinal.{u}) := Cardinal.ord_aleph _
  have cap : #(ℵ₁ : Cardinal.{u}).ord.ToType ≤ κ :=
    (Cardinal.mk_ord_toType _).trans_le alephOne_lt_alephTwo.le
  have κcof : ℵ₀ < κ.ord.cof := by
    rw [alephTwo_regular.cof_ord]
    exact Cardinal.aleph0_lt_aleph_one.trans alephOne_lt_alephTwo
  have dLarge : ω ≤ d :=
    (Ordinal.omega0_le_omega 1).trans ((le_self_add).trans lo.le)
  have absorb : κ.ord * κ.ord ^ d = κ.ord ^ d := absorb_base_power κ dLarge
  have p := ParallelAntichains.ordinal_partition_of_no_cover
    (I := (ℵ₁ : Cardinal.{u}).ord.ToType) κcof cap (κ.ord ^ d)
    noCover
  have baseLarge : 1 < κ.ord := (Ordinal.one_lt_omega0).trans_le (by
    rw [κord]
    exact Ordinal.omega0_le_omega _)
  refine ⟨κ.ord ^ d, ?_, ?_, absorb ▸ p⟩
  · rw [← κord]
    exact (Ordinal.opow_lt_opow_iff_right baseLarge).mpr lo
  · rw [← alephTwo_succ_ord] at hi ⊢
    exact power_below_succ_ord κ
      (Cardinal.aleph0_lt_aleph_one.le.trans alephOne_lt_alephTwo.le) hi

theorem boundedHeightClosure {κ : Cardinal.{u}} (inf : ℵ₀ ≤ κ)
    (h : Ordinal.{u} → Ordinal.{u}) (bounded : ∀ x < (Order.succ κ).ord, h x < (Order.succ κ).ord)
    (l : Ordinal.{u}) (hl : l < (Order.succ κ).ord) :
    ∃ d : Ordinal.{u}, l < d ∧ d < (Order.succ κ).ord ∧
      ∃ b : ℕ → Ordinal.{u}, (∀ a < d, ∃ n, a < b n) ∧ (∀ n, h (b n) < d) := by
  let T := (Order.succ κ).ord
  have Tlim : Order.IsSuccLimit T := Ordinal.one_lt_cof_iff.mp (by
    change 1 < ((Order.succ κ).ord).cof
    rw [(Cardinal.isRegular_succ inf).cof_ord]
    exact Cardinal.one_lt_aleph0.trans (inf.trans_lt (Order.lt_succ κ)))
  let b : ℕ → Ordinal.{u} := Nat.rec (Order.succ l) (fun _ a => Order.succ (max a (h a)))
  have b0 : b 0 = Order.succ l := rfl
  have bs (n : ℕ) : b (n+1) = Order.succ (max (b n) (h (b n))) := rfl
  have bT (n : ℕ) : b n < T := by
    induction n with
    | zero => exact Tlim.succ_lt hl
    | succ n ih => exact Tlim.succ_lt (max_lt_iff.mpr ⟨ih, bounded _ ih⟩)
  let B (n : ULift.{u} ℕ) := b n.down
  let d := ⨆ n, B n
  have small : d < T := by
    apply Ordinal.iSup_lt_of_lt_cof
    · change #(ULift.{u} ℕ) < ((Order.succ κ).ord).cof
      rw [(Cardinal.isRegular_succ inf).cof_ord]
      simpa using inf.trans_lt (Order.lt_succ κ)
    · exact fun n => bT n.down
  refine ⟨d, (Order.lt_succ l).trans_le (Ordinal.le_iSup B (ULift.up 0)), small, b, ?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp ha
    exact ⟨n.down, hn⟩
  · intro n
    have hn : h (b n) < b (n+1) := by
      rw [bs]
      exact (le_max_right _ _).trans_lt (Order.lt_succ _)
    exact hn.trans_le (Ordinal.le_iSup B (ULift.up (n+1)))

/-- Jean Larson, *A GCH Example of an Ordinal Graph with no Infinite Path*
(1987), Question 4.5. The single power-set equality is weaker than GCH.
`Partition α` is the ray-or-full-order-type-independent-set relation. -/
theorem larson_question_4_5 (arithmetic : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ (2 : Ordinal.{u})) :
    ∃ α : Ordinal.{u}, (ω_ (2 : Ordinal.{u})) ^ (ω_ (1 : Ordinal.{u}) + 2) < α ∧
      α < ω_ (3 : Ordinal.{u}) ∧ Partition α := by
  let κ : Cardinal.{u} := ℵ_ (2 : Ordinal.{u})
  let μ : Cardinal.{u} := ℵ₁
  let : Fact (ℵ₀ < μ) := ⟨Cardinal.aleph0_lt_aleph_one⟩
  let I := IsolatedAudit.smallIdeal alephOne_regular (Cardinal.mk_ord_toType μ)
  have inf : ℵ₀ ≤ κ :=
    Cardinal.aleph0_lt_aleph_one.le.trans alephOne_lt_alephTwo.le
  have powers : κ ^ #μ.ord.ToType = κ := by
    rw [Cardinal.mk_ord_toType]
    exact kappa_pow_alephOne arithmetic
  have bounded (b : Ordinal.{u}) (hb : b < (Order.succ κ).ord) :
      profileHeight I b < (Order.succ κ).ord :=
    profileHeight_lt_succ_ord I inf powers hb
  have lo : ω_ (1 : Ordinal.{u}) + 2 < (Order.succ κ).ord :=
    alephTwo_succ_ord.symm ▸ larson_lower_exponent_lt
  obtain ⟨d, hdlo, hdhi, b, hcof, hheight⟩ :=
    boundedHeightClosure inf (profileHeight I) bounded _ lo
  have hd : d ≠ 0 := ((zero_le : 0 ≤ ω_ (1 : Ordinal.{u}) + 2).trans_lt hdlo).ne'
  have noCover := IsolatedAudit.noCoverOfBoundedRanks alephTwo_regular alephOne_regular
    alephOne_lt_alephTwo d hd b hcof
    (fun n f => (rank_lt_profileHeight I f).trans (hheight n)) (width := ℵ₀)
    Cardinal.aleph0_lt_aleph_one.le
  exact partition_at_witness hdlo (alephTwo_succ_ord ▸ hdhi) noCover

#print larson_question_4_5
#print axioms larson_question_4_5

end Erdos601.Larson45
