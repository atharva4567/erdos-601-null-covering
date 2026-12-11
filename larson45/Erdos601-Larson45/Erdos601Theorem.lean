import Erdos601Graph
import Erdos601NullCovering
import Erdos601Countable
import Erdos601Gluing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order

namespace Erdos601

open Set MeasureTheory
open scoped ENNReal Ordinal Cardinal

universe u

/-- The statement of the manuscript's null-covering theorem. -/
def NullCoveringPartitionStatement : Prop :=
  ∀ α : Ordinal.{u}, Order.IsSuccLimit α → α.card < cantorCovNull.{u} fairCoin → Partition α

section UncountableBase

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

private def bitOffset : ℕ → ℕ
  | 0 => 0
  | n+1 => bitOffset n + (n+2)

private theorem bitOffset_mono : Monotone bitOffset :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

private def stageBits (n : ℕ) (x : ℕ → Bool) : Fin (n+2) → Bool :=
  fun i ↦ x (bitOffset n + i.val)

private noncomputable def sliceIndex (n : ℕ) : (Fin (n+2) → Bool) ≃ Fin (2^(n+2)) :=
  Fintype.equivFinOfCardEq (by simp)

private def stagePool (depth : V → ℕ) (n : ℕ) (S : Set V) : Set V :=
  S ∩ {v | depth v = n}

private def slicePick (depth : V → ℕ) (n : ℕ) (S : Set V) (i : Fin (2^(n+2))) : Set V :=
  Subtype.val '' omegaSlice (stagePool depth n S) _ i

private theorem slicePick_subset (depth : V → ℕ) (n : ℕ) (S : Set V) (i : Fin (2^(n+2))) :
    slicePick depth n S i ⊆ stagePool depth n S := by
  rintro _ ⟨v, _, rfl⟩
  exact v.property

private theorem slicePick_disjoint (depth : V → ℕ) (n : ℕ) (S : Set V) {i j : Fin (2^(n+2))}
    (hij : i ≠ j) : Disjoint (slicePick depth n S i) (slicePick depth n S j) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  have heq : b = a := Subtype.ext hba
  exact Set.disjoint_left.mp (disjoint_omegaSlices (V := stagePool depth n S) hij) ha (heq ▸ hb)

private noncomputable def cantorPick (depth : V → ℕ) (x : ℕ → Bool) (n : ℕ) (S : Set V) : Set V :=
  slicePick depth n S (sliceIndex n (stageBits n x))

/-- The slice antichain of the manuscript, with one fresh block of bits at
each depth. -/
noncomputable def cantorSliceAntichain (anc : V → V → Prop) (depth : V → ℕ)
    (x : ℕ → Bool) : Set V :=
  ⋃ n, cantorPick depth x n (depthAvailable anc (cantorPick depth x) n)

theorem cantorSliceAntichain_isAntichain (anc : V → V → Prop) (depth : V → ℕ)
    (hdepth : ∀ {v w}, anc v w → depth v < depth w) (x : ℕ → Bool) :
    ∀ v ∈ cantorSliceAntichain anc depth x, ∀ w ∈ cantorSliceAntichain anc depth x, ¬ anc v w :=
  depth_selection_antichain anc depth (cantorPick depth x) hdepth
    (fun n S ↦ slicePick_subset depth n S _)

private theorem stageBits_congr (n : ℕ) {x y : ℕ → Bool}
    (h : ∀ k < bitOffset (n+1), x k = y k) : stageBits n x = stageBits n y := by
  funext i
  exact h _ (Nat.add_lt_add_left i.isLt _)

private theorem available_congr (anc : V → V → Prop) (depth : V → ℕ) (n : ℕ)
    {x y : ℕ → Bool} (h : ∀ k < bitOffset n, x k = y k) :
    depthAvailable anc (cantorPick depth x) n = depthAvailable anc (cantorPick depth y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun k hk ↦ h k (hk.trans_le (bitOffset_mono (Nat.le_succ n))))
    simp only [depthAvailable, hp, cantorPick, stageBits_congr n h]

private def padPrefix {n : ℕ} (b : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < n then b ⟨k, h⟩ else false

private theorem padPrefix_bitPrefix {n : ℕ} (x : ℕ → Bool) (k : ℕ) (h : k < n) :
    padPrefix (bitPrefix n x) k = x k := by simp [padPrefix, h, bitPrefix]

private def candidates (anc : V → V → Prop) (depth : V → ℕ) (J : Set V)
    (e n : ℕ) (x : ℕ → Bool) : Set V :=
  stagePool depth e (depthAvailable anc (cantorPick depth x) n) ∩ J

private def losesCandidates (anc : V → V → Prop) (depth : V → ℕ) (J : Set V)
    (e d : ℕ) (x : ℕ → Bool) : Prop :=
  ¬ (candidates anc depth J e d x).Countable ∧ (candidates anc depth J e (d+1) x).Countable

private theorem candidates_succ (anc : V → V → Prop) (depth : V → ℕ)
    (J : Set V) (e d : ℕ) (x : ℕ → Bool) :
    candidates anc depth J e (d+1) x =
      candidates anc depth J e d x \
      {w | ∃ v ∈ cantorPick depth x d (depthAvailable anc (cantorPick depth x) d), anc v w} := by
  ext w
  simp only [candidates, stagePool, depthAvailable, mem_inter_iff, mem_sdiff, mem_ofPred_eq]
  tauto

private theorem losesCandidates_congr (anc : V → V → Prop) (depth : V → ℕ)
    (J : Set V) (e d : ℕ) {x y : ℕ → Bool} (h : ∀ k < bitOffset (d+1), x k = y k) :
    losesCandidates anc depth J e d x ↔ losesCandidates anc depth J e d y := by
  have hp := available_congr anc depth d
    (fun k hk ↦ h k (hk.trans_le (bitOffset_mono (Nat.le_succ d))))
  have hnext := available_congr anc depth (d+1) h
  simp only [losesCandidates, candidates, hp, hnext]

private theorem at_most_one_failing_extension (anc : V → V → Prop) (depth : V → ℕ)
    (huniq : ∀ {v w z}, depth v = depth w → anc v z → anc w z → v = w)
    (J : Set V) (e d : ℕ) (p : Fin (bitOffset d) → Bool) (t₁ t₂ : Fin (d+2) → Bool)
    (h₁ : losesCandidates anc depth J e d (padPrefix (Fin.append p t₁)))
    (h₂ : losesCandidates anc depth J e d (padPrefix (Fin.append p t₂))) : t₁ = t₂ := by
  let x := padPrefix (Fin.append p t₁)
  let y := padPrefix (Fin.append p t₂)
  have hprior : ∀ k < bitOffset d, x k = y k := by
    intro k hk
    have hk' : k < bitOffset d + (d+2) := hk.trans_le (Nat.le_add_right _ _)
    change padPrefix (Fin.append p t₁) k = padPrefix (Fin.append p t₂) k
    simp only [padPrefix, dif_pos hk']
    exact (Fin.append_left p t₁ ⟨k, hk⟩).trans (Fin.append_left p t₂ ⟨k, hk⟩).symm
  have hbits (t : Fin (d+2) → Bool) : stageBits d (padPrefix (Fin.append p t)) = t := by
    funext i
    have hi : bitOffset d + i.val < bitOffset d + (d+2) := Nat.add_lt_add_left i.isLt _
    change padPrefix (Fin.append p t) (bitOffset d + i.val) = t i
    simp only [padPrefix, dif_pos hi]
    exact Fin.append_right p t i
  let S := depthAvailable anc (cantorPick depth x) d
  have hS : depthAvailable anc (cantorPick depth y) d = S := (available_congr anc depth d hprior).symm
  have hx : cantorPick depth x d S = slicePick depth d S (sliceIndex d t₁) := by
    rw [cantorPick, hbits]
  have hy : cantorPick depth y d S = slicePick depth d S (sliceIndex d t₂) := by
    rw [cantorPick, hbits]
  by_contra hne
  have hd := slicePick_disjoint depth d S (fun heq ↦ hne ((sliceIndex d).injective heq))
  have hc₁ : (candidates anc depth J e d x \
      {w | ∃ v ∈ slicePick depth d S (sliceIndex d t₁), anc v w}).Countable := by
    have h := h₁.2
    change (candidates anc depth J e (d+1) x).Countable at h
    rw [candidates_succ, hx] at h
    exact h
  have hc₂ : (candidates anc depth J e d x \
      {w | ∃ v ∈ slicePick depth d S (sliceIndex d t₂), anc v w}).Countable := by
    have h := h₂.2
    change (candidates anc depth J e (d+1) y).Countable at h
    rw [candidates_succ, hS, hy] at h
    simpa only [candidates, hS] using h
  exact (uncountable_survivors_of_disjoint_slices anc depth d _ _ _ h₁.1
    (fun _ h ↦ (slicePick_subset depth d S _ h).2)
    (fun _ h ↦ (slicePick_subset depth d S _ h).2) hd
    (fun hv hw ↦ huniq (hv.trans hw.symm))).elim (fun h ↦ h hc₁) (fun h ↦ h hc₂)

/-- The uncountable base certificate. The same random antichain works
for every convex block of type ω₁, each with probability at least 1/2. -/
theorem cantorSliceAntichain_omega_one_certificate (anc : V → V → Prop) (depth : V → ℕ)
    (huniq : ∀ {v w z}, depth v = depth w → anc v z → anc w z → v = w)
    (J : Set V) (hJ : inheritedType J = ω₁)
    (hconvex : ∀ x ∈ J, ∀ z ∈ J, ∀ y, x ≤ y → y ≤ z → y ∈ J) :
    ∃ D : Set (ℕ → Bool), IsClopen D ∧ MeasurableSet D ∧ 1 / 2 ≤ fairCantor D ∧
      ∀ x ∈ D, inheritedType (cantorSliceAntichain anc depth x ∩ J) = ω₁ := by
  classical
  have hJunc : ¬ J.Countable := by
    intro h
    have hcard : #J = ℵ₁ := by
      rw [← Ordinal.card_type (α := J) LT.lt]
      change (inheritedType J).card = ℵ₁
      rw [hJ, Ordinal.card_omega]
    exact Cardinal.aleph0_lt_aleph_one.not_ge
      (hcard ▸ Cardinal.le_aleph0_iff_set_countable.mpr h)
  let lev (e : ℕ) : Set V := {v | depth v = e} ∩ J
  have hlev : ∃ e, ¬ (lev e).Countable := by
    by_contra! h
    apply hJunc ((Set.countable_iUnion h).mono ?_)
    intro x hx
    exact mem_iUnion.mpr ⟨depth x, rfl, hx⟩
  obtain ⟨e, he⟩ := hlev
  let bad (d : ℕ) : Set (ℕ → Bool) := {x | losesCandidates anc depth J e d x}
  let badPrefix (d : ℕ) : Set (Fin (bitOffset d + (d+2)) → Bool) :=
    {p | losesCandidates anc depth J e d (padPrefix p)}
  have hbad (d : ℕ) : bad d = bitPrefix (bitOffset d + (d+2)) ⁻¹' badPrefix d := by
    ext x
    exact losesCandidates_congr anc depth J e d
      (fun k hk ↦ (padPrefix_bitPrefix x k hk).symm)
  have hmeas (d : ℕ) : MeasurableSet (bad d) := by
    rw [hbad]
    exact (Set.to_countable (badPrefix d)).measurableSet.preimage (measurable_bitPrefix _)
  have hclopen (d : ℕ) : IsClopen (bad d) := by
    rw [hbad]
    exact (isClopen_discrete _).preimage (continuous_pi fun i ↦ continuous_apply i.val)
  have hbound (d : ℕ) : fairCantor (bad d) ≤ (1 / 2 : ℝ≥0∞)^(d+2) := by
    rw [hbad]
    exact fairCantor_unique_extension_bound (bitOffset d) (d+2)
      (fun p ↦ p ∈ badPrefix d) (at_most_one_failing_extension anc depth huniq J e d)
  let D := (⋃ d ∈ Finset.range e, bad d)ᶜ
  refine ⟨D, (isClopen_biUnion_finset (fun d _ ↦ hclopen d)).compl,
    (MeasurableSet.biUnion (Finset.range e).finite_toSet.countable
    (fun d _ ↦ hmeas d)).compl,
    measure_avoiding_dyadic_failures (μ := fairCantor) e bad
      (fun d _ ↦ hmeas d) (fun d _ ↦ hbound d), ?_⟩
  intro x hx
  have hsurv : ∀ n ≤ e, ¬ (candidates anc depth J e n x).Countable := by
    intro n
    induction n with
    | zero => simpa only [candidates, stagePool, depthAvailable, univ_inter] using fun _ ↦ he
    | succ n ih =>
      intro hn hcount
      have hfail : x ∈ bad n := ⟨ih (Nat.le_of_succ_le hn), hcount⟩
      exact hx (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hfail⟩)
  let S := depthAvailable anc (cantorPick depth x) e
  let R := stagePool depth e S
  let K : Set R := Subtype.val ⁻¹' J
  have hK : ¬ K.Countable := by
    intro h
    apply hsurv e le_rfl ((h.image Subtype.val).mono ?_)
    intro v hv
    exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
  have hKconvex : ∀ a ∈ K, ∀ c ∈ K, ∀ b, a ≤ b → b ≤ c → b ∈ K := by
    intro a ha c hc b hab hbc
    exact hconvex a.1 ha c.1 hc b.1 hab hbc
  let i := sliceIndex e (stageBits e x)
  have hslice := uncountable_inter_omegaSlice i K hKconvex hK
  apply type_eq_omega_one_of_not_countable _ J inter_subset_right hJ
  intro hcount
  apply hslice
  have hsubset : K ∩ omegaSlice R _ i ⊆
      Subtype.val ⁻¹' (cantorSliceAntichain anc depth x ∩ J) := by
    intro v hv
    exact ⟨mem_iUnion.mpr ⟨e, ⟨v, hv.2, rfl⟩⟩, hv.1⟩
  exact (hcount.preimage Subtype.val_injective).mono hsubset

end UncountableBase

section Powers

open Ordinal

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

private def ConvexBlock (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ y, x ≤ y → y ≤ z → y ∈ S

private def childBlock (J : Set V) (a b : Ordinal.{u}) : Set V :=
  Subtype.val '' ordinalBlock J a b

private theorem childBlock_subset (J : Set V) (a b : Ordinal.{u}) :
    childBlock J a b ⊆ J := by
  rintro _ ⟨v, _, rfl⟩
  exact v.property

private theorem childBlock_type (J : Set V) (a b : Ordinal.{u})
    (h : a + b ≤ inheritedType J) : inheritedType (childBlock J a b) = b := by
  classical
  let s := ordinalBlock J a b
  let e : ↥s ≃o ↥(childBlock J a b) :=
    { Equiv.Set.imageOfInjOn Subtype.val s Subtype.val_injective.injOn with
      map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr.symm.trans (ordinalBlock_type a b h)

private theorem childBlock_convex (J : Set V) (hJ : ConvexBlock J) (a b : Ordinal.{u}) :
    ConvexBlock (childBlock J a b) := by
  rintro x ⟨x', hx, rfl⟩ z ⟨z', hz, rfl⟩ y hxy hyz
  let y' : J := ⟨y, hJ _ x'.property _ z'.property _ hxy hyz⟩
  refine ⟨y', ⟨hx.1.trans ?_, ?_⟩, rfl⟩
  · exact (Ordinal.typein_le_typein LT.lt).2 (not_lt_of_ge (show x' ≤ y' from hxy))
  · exact ((Ordinal.typein_le_typein LT.lt).2 (not_lt_of_ge (show y' ≤ z' from hyz))).trans_lt hz.2

private theorem omega0_opow_omega_one : (ω : Ordinal.{u}) ^ ω₁ = ω₁ := by
  apply le_antisymm
  · apply (Ordinal.opow_le_of_isSuccLimit omega0_ne_zero (Cardinal.isSuccLimit_omega 1)).2
    intro a ha
    exact (Ordinal.isPrincipal_opow_omega 1 Ordinal.omega0_lt_omega_one ha).le
  · exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0

private structure PowerBlock (V : Type u) [LinearOrder V] [WellFoundedLT V]
    (β : Ordinal.{u}) where
  exponent : Ordinal.{u}
  vertices : Set V
  lower : β ≤ exponent
  convex : ConvexBlock vertices
  full : inheritedType vertices = ω ^ exponent

private theorem power_certificates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (β : Ordinal.{u}) (A : Ω → Set V) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hV : #V ≤ κ)
    (base : ∀ J, ConvexBlock J → inheritedType J = ω ^ β →
      ∃ D : Set Ω, MeasurableSet D ∧ 1 / 2 ≤ μ D ∧
        ∀ x ∈ D, inheritedType (A x ∩ J) = ω ^ β) :
    ∀ P : PowerBlock V β, Nonempty (NullCertificate μ κ (1 / 2)
      (fun x ↦ inheritedType (A x ∩ P.vertices) = ω ^ P.exponent)) := by
  classical
  let good (P : PowerBlock V β) (x : Ω) :=
    inheritedType (A x ∩ P.vertices) = ω ^ P.exponent
  apply wellFounded_null_certificates (fun a b : PowerBlock V β ↦ a.exponent < b.exponent)
    (InvImage.wf PowerBlock.exponent wellFounded_lt) κ hκ _ good
  intro P
  by_cases hbase : P.exponent = β
  · left
    have hp : ω ^ P.exponent = ω ^ β := congrArg (fun e : Ordinal ↦ ω ^ e) hbase
    obtain ⟨D, hm, hmeasure, hgood⟩ := base P.vertices P.convex (P.full.trans hp)
    refine ⟨⟨D, PEmpty, fun e ↦ e.elim, hm, hmeasure, ?_, fun e ↦ e.elim,
      fun x hx _ ↦ (hgood x hx).trans hp.symm⟩⟩
    simp
  · right
    have hstrict := lt_of_le_of_ne P.lower (Ne.symm hbase)
    obtain ⟨γ, hγ⟩ := show ∃ γ : Ordinal, P.exponent = γ from ⟨P.exponent, rfl⟩
    have hsub (x : Ω) : inheritedType (A x ∩ P.vertices) ≤ ω ^ γ :=
      (Ordinal.type_mono (inter_subset_right : A x ∩ P.vertices ⊆ P.vertices)).trans (P.full.trans (by rw [hγ])).le
    have hp : inheritedType P.vertices = ω ^ γ := P.full.trans (by rw [hγ])
    have hstrict' : β < γ := hγ ▸ hstrict
    have hγcase : Order.IsSuccLimit γ ∨ ∃ η, γ = Order.succ η := by
      induction γ using Ordinal.limitRecOn with
      | zero => exact False.elim (not_lt_of_ge bot_le hstrict')
      | add_one η _ => exact Or.inr ⟨η, (Order.succ_eq_add_one η).symm⟩
      | limit η hη _ => exact Or.inl hη
    rcases hγcase with hlimit | ⟨η, hη⟩
    · let exp (i : γ.ToType) : Ordinal.{u} := max β (Ordinal.typein LT.lt i)
      have hexp (i : γ.ToType) : exp i < γ := max_lt hstrict' (Ordinal.typein_lt_self i)
      let B (i : γ.ToType) : PowerBlock V β :=
        ⟨exp i, childBlock P.vertices 0 (ω ^ exp i), le_max_left _ _,
          childBlock_convex _ P.convex _ _, childBlock_type _ _ _ (by
            rw [zero_add, hp]
            exact Ordinal.opow_le_opow_right omega0_pos (hexp i).le)⟩
      have hcard : #γ.ToType ≤ κ := by
        rw [Cardinal.mk_toType]
        apply (Ordinal.card_le_card (Ordinal.right_le_opow γ Ordinal.one_lt_omega0)).trans
        rw [← hp, inheritedType, Ordinal.card_type]
        exact (Cardinal.mk_subtype_le _).trans hV
      refine ⟨γ.ToType, inferInstance, ?_, B, hcard, fun i ↦ hγ ▸ hexp i, ?_⟩
      · exact Ordinal.type_ne_zero_iff_nonempty.mp (by
          rw [Ordinal.type_toType]
          exact (bot_le.trans_lt hstrict').ne')
      · intro x hx
        unfold good
        rw [hγ]
        have hcofinal (η : Ordinal) (hη : η < γ) : ∃ i, η ≤ exp i := by
          let i := Ordinal.enum (α := γ.ToType) LT.lt ⟨η, by simp [hη]⟩
          have hi : Ordinal.typein LT.lt i = η := Ordinal.typein_enum LT.lt _
          exact ⟨i, hi ▸ le_max_right _ _⟩
        apply fullType_of_cofinal_powers hlimit exp
          (fun _ _ h ↦ max_le_max_left _ ((Ordinal.typein_le_typein LT.lt).2 (not_lt_of_ge h)))
          hcofinal (A x ∩ P.vertices) (fun i ↦ A x ∩ (B i).vertices)
        · exact fun i ↦ inter_subset_inter_right _ (childBlock_subset P.vertices 0 (ω ^ exp i))
        · exact hsub x
        · intro i
          obtain ⟨j, hij, hj⟩ := hx i
          exact ⟨j, hij, hj.ge⟩
    · have hηlow : β ≤ η := (Order.lt_succ_iff).1 (hη ▸ hstrict')
      let a (n : ℕ) := ω ^ η * (n : Ordinal)
      let B (n : ℕ) : PowerBlock V β :=
        ⟨η, childBlock P.vertices (a n) (ω ^ η), hηlow, childBlock_convex _ P.convex _ _,
          childBlock_type _ _ _ (by
            have h := (Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (n+1)) (Order.lt_succ η)).le
            simpa only [hp, hη, a, Nat.cast_add_one, mul_add, mul_one] using h)⟩
      refine ⟨ULift.{u} ℕ, inferInstance, inferInstance, fun n ↦ B n.down, ?_,
        fun _ ↦ hγ ▸ hη ▸ Order.lt_succ η, ?_⟩
      · simpa using hκ
      intro x hx
      unfold good
      rw [hγ, hη]
      apply fullType_of_cofinal_successor_blocks η (A x ∩ P.vertices) (fun n ↦ A x ∩ (B n).vertices)
        (fun n ↦ inter_subset_inter_right _ (childBlock_subset _ _ _))
      · rintro i j hij v ⟨_, v', hv, rfl⟩ w ⟨_, w', hw, rfl⟩
        apply (Ordinal.typein_lt_typein (α := P.vertices) LT.lt).mp
        apply hv.2.trans_le
        have hc : ((i+1 : ℕ) : Ordinal) ≤ (j : Ordinal) := by exact_mod_cast hij
        have hm := (mul_le_mul_right hc (ω ^ η)).trans hw.1
        simpa only [a, Nat.cast_add_one, mul_add, mul_one] using hm
      · exact hη ▸ hsub x
      · intro i
        obtain ⟨j, hij, hj⟩ := hx (ULift.up i)
        exact ⟨j.down, hij, hj.ge⟩

/-- The null-covering theorem for a power of ω whose exponent is uncountable. -/
theorem partition_uncountable_power (γ : Ordinal.{u}) (hγ : ω₁ ≤ γ)
    (hsmall : (ω ^ γ).card < cantorCovNull.{u} fairCoin) : Partition (ω ^ γ) := by
  classical
  intro G hG
  obtain ⟨T, p, _, hp, hsub, _⟩ := exists_normal_rayless_comparability hG
  let V := (ω ^ γ).ToType
  let depth (v : V) := (p v).length
  let A := cantorSliceAntichain (PathAncestor p) depth
  have hpinj : Function.Injective p := fun v w heq ↦
    Option.some.inj ((hp v).2.symm.trans (heq ▸ (hp w).2))
  have hκ : ℵ₀ ≤ (ω ^ γ).card := by
    rw [Ordinal.card_omega0_opow (hγ.trans_lt' (show 0 < ω₁ from
      (Cardinal.isSuccLimit_omega 1).bot_lt)).ne']
    exact le_max_left _ _
  let root : PowerBlock V ω₁ :=
    ⟨γ, Set.univ, hγ, fun _ _ _ _ _ _ _ ↦ mem_univ _,
      OrderIso.Set.univ.ordinalType_congr.trans (Ordinal.type_toType _)⟩
  have hcert := power_certificates fairCantor ω₁ A _ hκ (Cardinal.mk_toType _).le
    (fun J hJ htype ↦ by
      obtain ⟨D, _, hM, hμ, hD⟩ := cantorSliceAntichain_omega_one_certificate (PathAncestor p) depth
        (fun h ↦ PathAncestor.unique_at_length hpinj h) J (htype.trans omega0_opow_omega_one) hJ
      exact ⟨D, hM, hμ, fun x hx ↦ (hD x hx).trans omega0_opow_omega_one.symm⟩) root
  obtain ⟨x, hx⟩ := (Classical.choice hcert).exists_good fairCoin (by norm_num) hsmall
  refine ⟨A x, ?_, ?_⟩
  · intro v w hv hw hadj
    have ha := cantorSliceAntichain_isAntichain (PathAncestor p) depth
      (PathAncestor.length_lt hpinj) x
    exact (hsub hadj).elim (ha v hv w hw) (ha w hw v hv)
  · change inheritedType (A x) = ω ^ γ
    simpa only [root, inter_univ] using hx

end Powers

section CanonicalOmegaBlocks

open Ordinal

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

private noncomputable def omegaQuot (v : V) : Ordinal.{u} :=
  Ordinal.typein LT.lt v / ω

private def omegaChunk (q : Ordinal.{u}) : Set V := {v | omegaQuot v = q}

private theorem omegaChunk_eq (q : Ordinal.{u}) :
    omegaChunk (V := V) q = ordinalBlock V (ω * q) ω := by
  ext v
  exact Ordinal.div_eq_iff omega0_ne_zero |>.trans (by simp only [mul_add, mul_one]; rfl)

private theorem omegaChunk_type (hV : Order.IsSuccLimit (typeLT V)) (v : V) :
    inheritedType (omegaChunk (omegaQuot v) : Set V) = ω := by
  obtain ⟨k, hk⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hV.isSuccPrelimit
  have hv := Ordinal.typein_lt_type LT.lt v
  have hq : omegaQuot v < k := (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).mp (hk ▸ hv)
  rw [omegaChunk_eq]
  apply ordinalBlock_type
  rw [← Ordinal.mul_succ, hk]
  exact mul_le_mul_right (Order.succ_le_of_lt hq) ω

private theorem below_omegaChunk_lt {v w : V} (h : omegaQuot v < omegaQuot w) : v < w := by
  apply (Ordinal.typein_lt_typein LT.lt).1
  have hcomp : ω * Order.succ (omegaQuot v) ≤ ω * omegaQuot w :=
    mul_le_mul_right (Order.succ_le_of_lt h) ω
  exact (Ordinal.lt_mul_succ_div _ omega0_ne_zero).trans_le
    (hcomp.trans (Ordinal.mul_div_le _ _))

private theorem infinite_of_type_omega (J : Set V) (htype : inheritedType J = ω) :
    J.Infinite := by
  have hcard : #J = ℵ₀ := by
    rw [← Ordinal.card_type (α := J) LT.lt]
    change (inheritedType J).card = ℵ₀
    rw [htype, Ordinal.card_omega0]
  exact Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp hcard.ge)

private theorem finite_before_in_omega (J : Set V) (htype : inheritedType J = ω)
    (v : V) (hv : v ∈ J) : {w ∈ J | w < v}.Finite := by
  let a : J := ⟨v, hv⟩
  have hlt : Ordinal.typein LT.lt a < ω := htype ▸ Ordinal.typein_lt_type LT.lt a
  have hcard : #(Set.Iio a) < ℵ₀ := by
    rw [← Ordinal.card_type (α := Set.Iio a) LT.lt, Ordinal.type_Iio_lt]
    have hlt' : Ordinal.typein LT.lt a < ω_ (0 : Ordinal.{u}) := by
      simpa only [Ordinal.omega_zero] using hlt
    have hc := Cardinal.lt_omega_iff_card_lt.mp hlt'
    simpa only [Cardinal.aleph_zero] using hc
  have hfin := Set.finite_coe_iff.mp (Cardinal.mk_lt_aleph0_iff.mp hcard)
  apply (hfin.image (Subtype.val : J → V)).subset
  intro w hw
  exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩

/-- A convex interval of type ω contains a final segment of one canonical
ω-block. This lets the marking construction use just the disjoint blocks. -/
private theorem omega_convex_cofinite_chunk (hV : Order.IsSuccLimit (typeLT V))
    (J : Set V) (hJ : ConvexBlock J) (htype : inheritedType J = ω) :
    ∃ v ∈ J, J ⊆ omegaChunk (omegaQuot v) ∧ (omegaChunk (omegaQuot v) \ J).Finite := by
  have hinf := infinite_of_type_omega J htype
  obtain ⟨v, hv⟩ := hinf.nonempty
  have hnot (a b : V) (ha : a ∈ J) (hb : b ∈ J) : ¬ omegaQuot a < omegaQuot b := by
    intro hab
    let K : Set V := omegaChunk (omegaQuot a)
    have hK := omegaChunk_type hV a
    have haK : a ∈ K := rfl
    have htail : (K \ {w ∈ K | w < a}).Infinite :=
      (infinite_of_type_omega K hK).sdiff (finite_before_in_omega K hK a haK)
    apply htail ((finite_before_in_omega J htype b hb).subset ?_)
    intro w hw
    have hw' : omegaQuot w = omegaQuot a := hw.1
    have hwb : w < b := below_omegaChunk_lt (hw'.symm ▸ hab)
    have haw : a ≤ w := le_of_not_gt fun h ↦ hw.2 ⟨hw.1, h⟩
    exact ⟨hJ a ha b hb w haw hwb.le, hwb⟩
  have hsub : J ⊆ omegaChunk (omegaQuot v) := by
    intro w hw
    exact le_antisymm (le_of_not_gt (hnot v w hv hw)) (le_of_not_gt (hnot w v hw hv))
  refine ⟨v, hv, hsub, (finite_before_in_omega _ (omegaChunk_type hV v) v rfl).subset ?_⟩
  intro w hw
  refine ⟨hw.1, ?_⟩
  by_contra! hvw
  apply hinf ((finite_before_in_omega _ (omegaChunk_type hV v) w hw.1).subset ?_)
  intro z hz
  refine ⟨hsub hz, lt_of_not_ge ?_⟩
  intro hwz
  exact hw.2 (hJ v hv z hz w hvw hwz)

private theorem type_eq_omega_of_infinite_subset (A J : Set V) (hAJ : A ⊆ J)
    (hJ : inheritedType J = ω) (hA : A.Infinite) : inheritedType A = ω := by
  apply le_antisymm ((Ordinal.type_mono hAJ).trans hJ.le)
  change ω ≤ typeLT ↥A
  rw [← Cardinal.ord_aleph0, Cardinal.ord_le, Ordinal.card_type]
  exact Cardinal.aleph0_le_mk_iff.mpr (Set.infinite_coe_iff.mpr hA)

/-- The countable base certificates, simultaneously for every convex
interval of type ω. -/
private theorem countable_omega_certificates [Countable V] (p : V → List V)
    (hG : Rayless (pathComparability p)) (hV : Order.IsSuccLimit (typeLT V)) :
    ∃ A : (V → ℕ → Bool) → Set V,
      (∀ x, GraphIndependent (pathComparability p) (A x)) ∧
      ∀ J, ConvexBlock J → inheritedType J = ω →
        ∃ D : Set (V → ℕ → Bool), MeasurableSet D ∧ 1 / 2 ≤ markingMeasure V D ∧
          ∀ x ∈ D, inheritedType (A x ∩ J) = ω := by
  classical
  let Q := Set.range (omegaQuot : V → Ordinal.{u})
  have : Countable Q := (Set.countable_range _).to_subtype
  obtain ⟨idx, hidx⟩ := exists_injective_nat Q
  have hblocks (q : Q) : ∃ B ⊆ omegaChunk q.1, B.Infinite ∧ GraphIndependent (pathComparability p) B := by
    obtain ⟨v, hv⟩ := q.2
    exact infinite_independent_subset hG _ (infinite_of_type_omega _ (hv ▸ omegaChunk_type hV v))
  choose B hBsub hBinf hBind using hblocks
  let label (v : V) : Option ℕ :=
    if h : ∃ q, v ∈ B q then some (idx h.choose) else none
  have hlabel (q : Q) (v : V) : label v = some (idx q) ↔ v ∈ B q := by
    by_cases h : ∃ q, v ∈ B q
    · simp only [label, dif_pos h, Option.some.injEq, hidx.eq_iff]
      constructor
      · intro heq
        exact heq ▸ h.choose_spec
      · intro hv
        apply Subtype.ext
        exact (hBsub h.choose h.choose_spec).symm.trans (hBsub q hv)
    · unfold label
      rw [dif_neg h]
      exact iff_of_false (by intro heq; contradiction) (fun hv ↦ h ⟨q, hv⟩)
  have hanti (v w : V) (i : ℕ) (hv : label v = some i) (hw : label w = some i) :
      ¬ PathAncestor p v w := by
    have hvq : ∃ q, v ∈ B q := by
      by_contra h
      unfold label at hv
      rw [dif_neg h] at hv
      contradiction
    have hq : idx hvq.choose = i := by simpa only [label, dif_pos hvq, Option.some.injEq] using hv
    have hwq := (hlabel hvq.choose w).mp (hq.symm ▸ hw)
    exact fun ht ↦ hBind _ hvq.choose_spec hwq (Or.inl ht)
  have huniq (v w z : V) (i : ℕ) (hw : PathAncestor p w v) (hz : PathAncestor p z v)
      (hlw : label w = some i) (hlz : label z = some i) : w = z := by
    rcases PathAncestor.predecessor_comparable hw hz with h | h | h
    · exact h
    · exact False.elim (hanti w z i hlw hlz h)
    · exact False.elim (hanti z w i hlz hlw h)
  let A := retained (PathAncestor p) label
  refine ⟨A, ?_, ?_⟩
  · intro x v w hv hw h
    have a := retained_antichain (PathAncestor p) label x
    exact h.elim (a v hv w hw) (a w hw v hv)
  · intro J hJ htype
    obtain ⟨v, _, _, hcof⟩ := omega_convex_cofinite_chunk hV J hJ htype
    let q : Q := ⟨omegaQuot v, ⟨v, rfl⟩⟩
    have hq : {w | label w = some (idx q)} = B q := by
      ext w
      exact hlabel q w
    obtain ⟨D, hm, hmass, hgood⟩ := retained_infinite_measure (PathAncestor p) label
      (idx q) (hq ▸ hBinf q) (fun a b ↦ hanti a b (idx q)) huniq
    refine ⟨D, hm, hmass, ?_⟩
    intro x hx
    apply type_eq_omega_of_infinite_subset _ J inter_subset_right htype
    have hinf := hgood x hx
    rw [hq] at hinf
    apply (hinf.sdiff hcof).mono
    intro w hw
    refine ⟨hw.1.1, ?_⟩
    by_contra hn
    exact hw.2 ⟨hBsub q hw.1.2, hn⟩

/-- The null-covering theorem for powers of ω with positive countable
exponent. The exceptions are countable, so no cardinal hypothesis is used. -/
theorem partition_countable_power (γ : Ordinal.{u}) (hpos : 0 < γ) (hγ : γ < ω₁) :
    Partition (ω ^ γ) := by
  classical
  intro G hG
  obtain ⟨_, p, _, _, hsub, hGcomp⟩ := exists_normal_rayless_comparability hG
  let V := (ω ^ γ).ToType
  have hcard : #V = ℵ₀ := by
    rw [Cardinal.mk_toType, Ordinal.card_omega0_opow hpos.ne']
    exact max_eq_left (Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hγ))
  have : Countable V := Cardinal.mk_le_aleph0_iff.mp hcard.le
  have hlim : Order.IsSuccLimit (typeLT V) := by
    rw [Ordinal.type_toType]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hpos.ne'
  obtain ⟨A, ha, hbase⟩ := countable_omega_certificates p hGcomp hlim
  let root : PowerBlock V 1 :=
    ⟨γ, Set.univ, Order.one_le_iff_ne_zero.mpr hpos.ne', fun _ _ _ _ _ _ _ ↦ mem_univ _,
      OrderIso.Set.univ.ordinalType_congr.trans (Ordinal.type_toType _)⟩
  obtain ⟨C⟩ := power_certificates (markingMeasure V) 1 A ℵ₀ le_rfl hcard.le
    (fun J hJ ht ↦ by simpa only [Ordinal.opow_one] using hbase J hJ (ht.trans (Ordinal.opow_one _))) root
  have : Countable C.Index := Cardinal.mk_le_aleph0_iff.mp C.small
  have hnull : markingMeasure V (⋃ i, C.nullSet i) = 0 :=
    measure_iUnion_null (fun i ↦ (C.null i).2)
  have hm : (1 / 2 : ℝ≥0∞) ≤ markingMeasure V (C.positive \ ⋃ i, C.nullSet i) := by
    rw [measure_sdiff_null hnull]
    exact C.measure_positive
  have hpos' : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero ((hpos'.trans_le hm).ne')
  have hgood := C.sound x hx.1 (fun i hi ↦ hx.2 (mem_iUnion.mpr ⟨i, hi⟩))
  refine ⟨A x, fun _ _ hv hw h ↦ ha x hv hw (hsub h), ?_⟩
  change inheritedType (A x) = ω ^ γ
  simpa only [root, inter_univ] using hgood

end CanonicalOmegaBlocks

section FinalAssembly

open Ordinal

private structure FinitePowerPartition (V : Type u) [LinearOrder V] [WellFoundedLT V] where
  size : ℕ
  block : Fin size → Set V
  exponent : Fin size → Ordinal.{u}
  positive : ∀ i, 0 < exponent i
  full : ∀ i, inheritedType (block i) = ω ^ exponent i
  convex : ∀ i, ConvexBlock (block i)
  cover : ∀ v, ∃ i, v ∈ block i
  disjoint : ∀ i j, i ≠ j → Disjoint (block i) (block j)

private theorem inheritedType_image_subtype {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (J : Set V) (S : Set J) : inheritedType (Subtype.val '' S) = inheritedType S := by
  classical
  let e : ↥S ≃o ↥(Subtype.val '' S) :=
    { Equiv.Set.imageOfInjOn Subtype.val S Subtype.val_injective.injOn with
      map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr.symm

private theorem convex_image_subtype {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (J : Set V) (hJ : ConvexBlock J) (S : Set J) (hS : ConvexBlock S) :
    ConvexBlock (Subtype.val '' S) := by
  rintro x ⟨x', hx, rfl⟩ z ⟨z', hz, rfl⟩ y hxy hyz
  let y' : J := ⟨y, hJ _ x'.property _ z'.property _ hxy hyz⟩
  exact ⟨y', hS x' hx z' hz y' hxy hyz, rfl⟩

private theorem convex_ordinalBlock (V : Type u) [LinearOrder V] [WellFoundedLT V]
    (a b : Ordinal.{u}) : ConvexBlock (ordinalBlock V a b) := by
  intro x hx z hz y hxy hyz
  exact ⟨hx.1.trans ((Ordinal.typein_le_typein LT.lt).mpr (not_lt_of_ge hxy)),
    ((Ordinal.typein_le_typein LT.lt).mpr (not_lt_of_ge hyz)).trans_lt hz.2⟩

/-- The finite decomposition needed here follows by removing one leading
power at a time. It needs no extra assumptions on cofinality. -/
private theorem finite_power_partition (α : Ordinal.{u}) :
    ∀ (V : Type u) [LinearOrder V] [WellFoundedLT V],
      typeLT V = α → (α = 0 ∨ Order.IsSuccLimit α) → Nonempty (FinitePowerPartition V) := by
  classical
  refine (wellFounded_lt (α := Ordinal.{u})).induction
    (C := fun a ↦ ∀ (V : Type u) [LinearOrder V] [WellFoundedLT V],
      typeLT V = a → (a = 0 ∨ Order.IsSuccLimit a) → Nonempty (FinitePowerPartition V)) α ?_
  intro α ih
  · intro V _ _ hV hlim
    by_cases hzero : α = 0
    · have hEmpty : IsEmpty V := Ordinal.type_eq_zero_iff_isEmpty.mp (hV.trans hzero)
      exact ⟨⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun v ↦ (hEmpty.false v).elim, fun i ↦ i.elim0⟩⟩
    have hlim := hlim.resolve_left hzero
    let γ := Ordinal.log ω α
    have hγ : 0 < γ := Ordinal.log_pos Ordinal.one_lt_omega0 hlim.ne_bot
      (Ordinal.omega0_le_of_isSuccLimit hlim)
    let b := ω ^ γ
    let δ := α - b
    have hble : b ≤ α := Ordinal.opow_log_le_self ω hzero
    have hadd : b + δ = α := Ordinal.add_sub_cancel_of_le hble
    have hδlt : δ < α := Ordinal.sub_omega0_opow_log_lt hlim.ne_bot
    have hδ : δ = 0 ∨ Order.IsSuccLimit δ := by
      have h := (Ordinal.isSuccLimit_add_iff).mp (hadd.symm ▸ hlim)
      exact h.elim Or.inr (fun hh ↦ Or.inl hh.1)
    let H := ordinalBlock V 0 b
    let T := ordinalBlock V b δ
    have hH : inheritedType H = b := ordinalBlock_type _ _ (by simpa only [zero_add, hV] using hble)
    have hT : inheritedType T = δ := ordinalBlock_type _ _ (by rw [hadd, hV])
    have hcover (v : V) : v ∈ H ∨ v ∈ T := by
      by_cases hv : Ordinal.typein LT.lt v < b
      · exact Or.inl ⟨zero_le, by simpa only [zero_add] using hv⟩
      · refine Or.inr ⟨le_of_not_gt hv, ?_⟩
        change Ordinal.typein LT.lt v < b + δ
        rw [hadd, ← hV]
        exact Ordinal.typein_lt_type LT.lt v
    have hdis : Disjoint H T := Set.disjoint_left.mpr fun v hv ht ↦
      (not_lt_of_ge ht.1) (by simpa only [zero_add] using hv.2)
    obtain ⟨P⟩ := ih δ hδlt T hT hδ
    let J : Fin (P.size+1) → Set V := Fin.cases H (fun i ↦ Subtype.val '' P.block i)
    let e : Fin (P.size+1) → Ordinal.{u} := Fin.cases γ P.exponent
    refine ⟨⟨P.size+1, J, e, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      exact Fin.cases hγ P.positive i
    · intro i
      refine Fin.cases hH ?_ i
      intro j
      simpa only [J, e, Fin.cases_succ, inheritedType_image_subtype] using P.full j
    · intro i
      refine Fin.cases (convex_ordinalBlock V 0 b) ?_ i
      exact fun j ↦ convex_image_subtype T (convex_ordinalBlock V b δ) _ (P.convex j)
    · intro v
      rcases hcover v with hv | hv
      · exact ⟨0, hv⟩
      · obtain ⟨i, hi⟩ := P.cover ⟨v,hv⟩
        exact ⟨i.succ, ⟨⟨v,hv⟩, hi, rfl⟩⟩
    · intro i j
      refine Fin.cases ?_ ?_ i <;> clear i
      · refine Fin.cases ?_ ?_ j
        · exact fun h ↦ False.elim (h rfl)
        · intro j _
          exact hdis.mono_right (by rintro _ ⟨v, _, rfl⟩; exact v.property)
      · intro i
        refine Fin.cases ?_ ?_ j
        · intro _
          exact hdis.symm.mono_left (by rintro _ ⟨v, _, rfl⟩; exact v.property)
        · intro j hne
          have hn : i ≠ j := fun h ↦ hne (congrArg Fin.succ h)
          apply Set.disjoint_left.mpr
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
          exact Set.disjoint_left.mp (P.disjoint _ _ hn) hx (Subtype.ext hxy ▸ hy)

private theorem graph_independent_in_block {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (hG : Rayless G) (J : Set V) (β : Ordinal.{u})
    (hJ : inheritedType J = β) (hpart : Partition β) :
    ∃ A ⊆ J, GraphIndependent G A ∧ inheritedType A = β := by
  classical
  have hiso : Nonempty ((LT.lt : J → J → Prop) ≃r (LT.lt : β.ToType → β.ToType → Prop)) := by
    apply Ordinal.type_eq.mp
    change typeLT ↥J = typeLT β.ToType
    rw [Ordinal.type_toType]
    exact hJ
  let e := (OrderIso.ofRelIsoLT (Classical.choice hiso)).symm
  let f (v : β.ToType) : V := (e v).val
  have hfinj : Function.Injective f := Subtype.val_injective.comp e.injective
  let H : SimpleGraph β.ToType :=
    { Adj := fun v w ↦ G.Adj (f v) (f w)
      symm := ⟨by intro _ _ h; exact h.symm⟩
      loopless := ⟨by intro _; exact G.irrefl⟩ }
  have hG' : Rayless H := by
    rintro ⟨g,hg,hedge⟩
    exact hG ⟨f ∘ g, hfinj.comp hg, hedge⟩
  obtain ⟨S, hS, htype⟩ := hpart H hG'
  let A := f '' S
  let eS : ↥S ≃o ↥A :=
    { Equiv.Set.imageOfInjOn f S hfinj.injOn with
      map_rel_iff' := e.le_iff_le }
  refine ⟨A, ?_, ?_, eS.ordinalType_congr.symm.trans htype⟩
  · rintro _ ⟨v, _, rfl⟩
    exact (e v).property
  · rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact hS hv hw

private theorem lt_across_disjoint_convex {V : Type u} [LinearOrder V] {S T : Set V}
    (hS : ConvexBlock S) (hT : ConvexBlock T) (hdis : Disjoint S T)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ S) (hd : d ∈ T) (hab : a < b) : c < d := by
  have hcb : c < b := lt_of_not_ge fun h ↦ Set.disjoint_left.mp hdis (hS a ha c hc b hab.le h) hb
  exact lt_of_not_ge fun h ↦ Set.disjoint_left.mp hdis hc (hT d hd b hb c h hcb.le)

private theorem full_of_full_on_partition {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (P : FinitePowerPartition V) (A : Set V)
    (hA : ∀ i, inheritedType (A ∩ P.block i) = ω ^ P.exponent i) :
    inheritedType A = typeLT V := by
  classical
  have hiso (i : Fin P.size) : Nonempty (↥(P.block i) ≃o ↥(A ∩ P.block i)) := by
    have h : typeLT ↥(P.block i) = typeLT ↥(A ∩ P.block i) := (P.full i).trans (hA i).symm
    obtain ⟨e⟩ := Ordinal.type_eq.mp h
    exact ⟨OrderIso.ofRelIsoLT e⟩
  let e (i : Fin P.size) := Classical.choice (hiso i)
  let index (v : V) := (P.cover v).choose
  have hin (v : V) : v ∈ P.block (index v) := (P.cover v).choose_spec
  let f (v : V) : A := ⟨(e (index v) ⟨v, hin v⟩).val,
    (e (index v) ⟨v, hin v⟩).property.1⟩
  have hf (v : V) : (f v).val ∈ P.block (index v) := (e (index v) ⟨v, hin v⟩).property.2
  have hvalue (v : V) (j : Fin P.size) (hv : v ∈ P.block j) (heq : index v = j) :
      (f v).val = (e j ⟨v, hv⟩).val := by
    subst j
    rfl
  have hmono : StrictMono f := by
    intro v w hlt
    change (f v).val < (f w).val
    by_cases heq : index v = index w
    · have hw : w ∈ P.block (index v) := heq.symm ▸ hin w
      have h := (e (index v)).strictMono (show (⟨v, hin v⟩ : P.block (index v)) < ⟨w, hw⟩ from hlt)
      rw [hvalue w (index v) hw heq.symm]
      exact h
    · exact lt_across_disjoint_convex (P.convex _) (P.convex _) (P.disjoint _ _ heq)
        (hin v) (hin w) (hf v) (hf w) hlt
  exact (OrderEmbedding.subtype (· ∈ A)).ltEmbedding.ordinal_type_le.antisymm
    (OrderEmbedding.ofStrictMono f hmono).ltEmbedding.ordinal_type_le

/-- Theorem 1. Every limit ordinal of cardinality below the covering number
of the fair-coin null ideal has the full-type independent-set property. -/
theorem null_covering_partition (α : Ordinal.{u}) (hα : Order.IsSuccLimit α)
    (hsmall : α.card < cantorCovNull.{u} fairCoin) : Partition α := by
  classical
  intro G hG
  obtain ⟨_, p, _, hp, hsub, hcomp⟩ := exists_normal_rayless_comparability hG
  obtain ⟨P⟩ := finite_power_partition α α.ToType (Ordinal.type_toType _) (Or.inr hα)
  have hblock (i : Fin P.size) : Partition (ω ^ P.exponent i) := by
    rcases lt_or_ge (P.exponent i) (ω₁ : Ordinal.{u}) with h | h
    · exact partition_countable_power _ (P.positive i) h
    · apply partition_uncountable_power _ h
      have hle : (ω ^ P.exponent i).card ≤ α.card := by
        rw [← P.full i, ← Cardinal.mk_toType α]
        change (typeLT ↥(P.block i)).card ≤ #α.ToType
        rw [Ordinal.card_type]
        exact Cardinal.mk_subtype_le _
      exact hle.trans_lt hsmall
  have hlocal (i : Fin P.size) : ∃ A ⊆ P.block i, GraphIndependent (pathComparability p) A ∧
      inheritedType A = ω ^ P.exponent i :=
    graph_independent_in_block _ hcomp _ _ (P.full i) (hblock i)
  choose S hS hin htype using hlocal
  have hpinj : Function.Injective p := fun v w heq ↦
    Option.some.inj ((hp v).2.symm.trans (heq ▸ (hp w).2))
  obtain ⟨A, _, hAind, hAfull⟩ := glue_finite_power_antichains p hpinj P.size P.exponent
    P.positive S htype hin
  have hf (i : Fin P.size) : inheritedType (A ∩ P.block i) = ω ^ P.exponent i := by
    apply le_antisymm ((Ordinal.type_mono inter_subset_right).trans (P.full i).le)
    rw [← hAfull i]
    exact Ordinal.type_mono (inter_subset_inter_right _ (hS i))
  refine ⟨A, fun _ _ hv hw h ↦ hAind hv hw (hsub h), ?_⟩
  exact (full_of_full_on_partition P A hf).trans (Ordinal.type_toType α)

theorem manuscript_theorem_one : NullCoveringPartitionStatement :=
  null_covering_partition

/-- The same conclusion under the convention that zero is a limit ordinal. -/
theorem null_covering_partition_including_zero (α : Ordinal.{u})
    (hα : Order.IsSuccPrelimit α) (hsmall : α.card < cantorCovNull.{u} fairCoin) : Partition α := by
  by_cases hz : α = 0
  · subst α
    intro G _
    exact ⟨∅, fun _ _ hv _ ↦ False.elim hv,
      Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance⟩
  · exact null_covering_partition α (Ordinal.isSuccLimit_iff.mpr ⟨hz, hα⟩) hsmall

/-- The stated consequence in Theorem 1 for all limit ordinals below ω₂. -/
theorem partition_below_omega_two_of_cov_gt_aleph_one (α : Ordinal.{u})
    (hα : Order.IsSuccLimit α) (hlt : α < ω_ (2 : Ordinal.{u}))
    (hcov : (ℵ₁ : Cardinal.{u}) < cantorCovNull.{u} fairCoin) : Partition α := by
  apply null_covering_partition α hα
  have hc := Cardinal.lt_omega_iff_card_lt.mp hlt
  have hsucc : Order.succ (ℵ₁ : Cardinal.{u}) = ℵ_ (2 : Ordinal.{u}) := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  rw [← hsucc, Order.lt_succ_iff] at hc
  exact hc.trans_lt hcov

end FinalAssembly

#print axioms cantorSliceAntichain_isAntichain
#print axioms cantorSliceAntichain_omega_one_certificate
#print axioms partition_uncountable_power
#print axioms partition_countable_power
#print axioms null_covering_partition
#print axioms manuscript_theorem_one
#print axioms null_covering_partition_including_zero
#print axioms partition_below_omega_two_of_cov_gt_aleph_one

end Erdos601
