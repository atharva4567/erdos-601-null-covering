import Erdos601Graph
import Erdos601NullCovering
import Mathlib.MeasureTheory.Measure.Prod

namespace Erdos601

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- Independent products on two index sets combine into the independent
product on their disjoint union. -/
private theorem product_rows_sum {I J X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ X)).symm
      ((Measure.infinitePi (fun _ : I ↦ μ)).prod (Measure.infinitePi (fun _ : J ↦ μ)))
      (Measure.infinitePi (fun _ : I ⊕ J ↦ μ)) := by
  classical
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ X)).symm
  refine ⟨e.measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  let L := (↑s.toLeft : Set I).pi (fun i ↦ t (Sum.inl i))
  let R := (↑s.toRight : Set J).pi (fun j ↦ t (Sum.inr j))
  have heq : e ⁻¹' (↑s : Set (I ⊕ J)).pi t = L ×ˢ R := by
    ext ⟨x, y⟩
    constructor
    · intro h
      exact ⟨fun i hi ↦ h (Sum.inl i) (by simpa using hi),
        fun j hj ↦ h (Sum.inr j) (by simpa using hj)⟩
    · rintro ⟨hx, hy⟩ (i | j) hi
      · exact hx i (by simpa using hi)
      · exact hy j (by simpa using hi)
  change Measure.map e _ _ = _
  rw [Measure.map_apply e.measurable (MeasurableSet.pi s.countable_toSet (fun i _ ↦ ht i)), heq,
    Measure.prod_prod, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  unfold L R
  rw [Measure.infinitePi_pi _ (fun i _ ↦ ht (Sum.inl i)),
    Measure.infinitePi_pi _ (fun j _ ↦ ht (Sum.inr j))]

section Marking

variable {V : Type*}

/-- An index labels an antichain. Its vertices get independent marks from
their own Cantor rows, each marked with probability 2^(-(i+2)). -/
def marked (label : V → Option ℕ) (x : V → ℕ → Bool) (v : V) : Prop :=
  ∃ i, label v = some i ∧ bitPrefix (i+2) (x v) = fun _ ↦ true

def retained (anc : V → V → Prop) (label : V → Option ℕ) (x : V → ℕ → Bool) : Set V :=
  {v | marked label x v ∧ ∀ u, anc u v → ¬ marked label x u}

theorem retained_antichain (anc : V → V → Prop) (label : V → Option ℕ) (x : V → ℕ → Bool) :
    ∀ v ∈ retained anc label x, ∀ w ∈ retained anc label x, ¬ anc v w := by
  intro v hv w hw h
  exact hw.2 v h hv.1

noncomputable def markingMeasure (V : Type*) : Measure (V → ℕ → Bool) :=
  Measure.infinitePi (fun _ : V ↦ fairCantor)

instance : IsProbabilityMeasure (markingMeasure V) := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : V ↦ fairCantor)))

private theorem measurableSet_marked (label : V → Option ℕ) (v : V) :
    MeasurableSet {x | marked label x v} := by
  cases h : label v with
  | none =>
    have heq : {x | marked label x v} = ∅ := by ext x; simp [marked, h]
    rw [heq]
    exact MeasurableSet.empty
  | some i =>
    have heq : {x | marked label x v} =
        (fun x : V → ℕ → Bool ↦ bitPrefix (i+2) (x v)) ⁻¹' {(fun _ ↦ true)} := by
      ext x
      simp [marked, h]
    rw [heq]
    exact (measurableSet_singleton _).preimage ((measurable_bitPrefix _).comp (measurable_pi_apply v))

private theorem mark_mass {label : V → Option ℕ} {v : V} {i : ℕ} (h : label v = some i) :
    markingMeasure V {x | marked label x v} = (1 / 2 : ℝ≥0∞)^(i+2) := by
  let B : Set (ℕ → Bool) := bitPrefix (i+2) ⁻¹' {(fun _ ↦ true)}
  have heq : {x | marked label x v} = (fun x : V → ℕ → Bool ↦ x v) ⁻¹' B := by
    ext x
    simp [marked, h, B]
  rw [heq]
  exact ((measurePreserving_eval_infinitePi (fun _ : V ↦ fairCantor) v).measure_preimage
      ((measurableSet_singleton _).preimage (measurable_bitPrefix _)).nullMeasurableSet).trans
    (fairCantor_prefix_mass (fun _ ↦ true))

private theorem tsum_marking_weights_le_half :
    (∑' i : ℕ, (1 / 2 : ℝ≥0∞)^(i+2)) ≤ 1 / 2 := by
  let h : ℝ≥0∞ := 1 / 2
  have hhalf : h + h = 1 := by simp [h, one_div, ← two_mul, ENNReal.mul_inv_cancel]
  have hsplit (n : ℕ) : h^(n+2) + h^(n+2) = h^(n+1) := by
    rw [show n+2 = (n+1)+1 by omega, pow_succ, ← mul_add, hhalf, mul_one]
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, h^(i+2)) + h^(n+1) = h := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, hsplit, ih]
  rw [ENNReal.tsum_eq_iSup_nat' tendsto_id]
  exact iSup_le fun n ↦ le_self_add.trans_eq (hsum n)

/-- Every candidate vertex is available with probability at least 1/2. -/
theorem available_measure [Countable V] (anc : V → V → Prop) (label : V → Option ℕ) (v : V)
    (hunique : ∀ u w i, anc u v → anc w v →
      label u = some i → label w = some i → u = w) :
    1 / 2 ≤ markingMeasure V {x | ∀ u, anc u v → ¬ marked label x u} := by
  classical
  let bad (i : ℕ) : Set (V → ℕ → Bool) :=
    ⋃ (u : V) (_ : anc u v ∧ label u = some i), {x | marked label x u}
  have hbadm (i : ℕ) : MeasurableSet (bad i) :=
    MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_marked label u
  have hbad (i : ℕ) : markingMeasure V (bad i) ≤ (1 / 2 : ℝ≥0∞)^(i+2) := by
    by_cases h : ∃ u, anc u v ∧ label u = some i
    · obtain ⟨u, ha, hlabel⟩ := h
      have hsub : bad i ⊆ {x | marked label x u} := by
        intro x hx
        obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hx
        exact (hunique w u i hw.1 ha hw.2 hlabel) ▸ hxw
      exact (measure_mono hsub).trans_eq (mark_mass hlabel)
    · have heq : bad i = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨u, hu, _⟩ := mem_iUnion₂.mp hx
        exact h ⟨u, hu⟩
      simp [heq]
  let U := ⋃ i, bad i
  have hu : markingMeasure V U ≤ 1 / 2 := by
    exact (measure_iUnion_le bad).trans ((ENNReal.tsum_le_tsum hbad).trans tsum_marking_weights_le_half)
  have heq : {x | ∀ u, anc u v → ¬ marked label x u} = Uᶜ := by
    ext x
    constructor
    · intro hx hU
      obtain ⟨i, hi⟩ := mem_iUnion.mp hU
      obtain ⟨u, hu, hm⟩ := mem_iUnion₂.mp hi
      exact hx u hu.1 hm
    · intro hx u hu ⟨i, hi, hm⟩
      exact hx (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨u, ⟨hu, hi⟩, ⟨i, hi, hm⟩⟩⟩)
  rw [heq, measure_compl (MeasurableSet.iUnion hbadm) (measure_ne_top _ _), measure_univ]
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    simp [one_div, ← two_mul, ENNReal.mul_inv_cancel]
  exact ENNReal.le_sub_of_add_le_left (measure_ne_top _ _)
    ((add_le_add_left hu (1 / 2)).trans_eq hhalf)

private theorem measurableSet_infinite_values {X : Type*} [MeasurableSpace X] [Countable V]
    (S : X → Set V) (hm : ∀ v, MeasurableSet {x | v ∈ S x}) :
    MeasurableSet {x | (S x).Infinite} := by
  classical
  have heq : {x | (S x).Infinite} = (⋃ F : Finset V, {x | S x ⊆ F})ᶜ := by
    ext x
    change ¬ (S x).Finite ↔ x ∉ ⋃ F : Finset V, {x | S x ⊆ F}
    rw [mem_iUnion]
    apply not_congr
    constructor
    · intro h
      exact ⟨h.toFinset, by simp⟩
    · rintro ⟨F, hF⟩
      exact F.finite_toSet.subset hF
  rw [heq]
  apply MeasurableSet.compl (MeasurableSet.iUnion ?_)
  intro F
  have heq' : {x | S x ⊆ (F : Set V)} = (⋃ (v : V) (_ : v ∉ F), {x | v ∈ S x})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    exact ⟨fun h v nv hv ↦ nv (h hv), fun h v hv ↦ by by_contra nv; exact h v nv hv⟩
  rw [heq']
  exact (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hm _).compl

private theorem available_measurable [Countable V] (anc : V → V → Prop)
    (label : V → Option ℕ) (v : V) :
    MeasurableSet {x | ∀ u, anc u v → ¬ marked label x u} := by
  have heq : {x | ∀ u, anc u v → ¬ marked label x u} =
      (⋃ (u : V) (_ : anc u v), {x | marked label x u})ᶜ := by
    ext x
    simp
  rw [heq]
  exact (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_marked label _).compl

private theorem infinite_of_hits_beyond {X : Type*} {a : ℕ → X}
    (hinj : Function.Injective a) {S : Set X} (h : ∀ n, ∃ m, n ≤ m ∧ a m ∈ S) :
    S.Infinite := by
  intro hf
  have hfin : (a ⁻¹' S).Finite := hf.preimage hinj.injOn
  obtain ⟨n, hn⟩ := hfin.bddAbove
  obtain ⟨m, hm, hms⟩ := h (n+1)
  exact (Nat.not_succ_le_self n) (hm.trans (hn hms))

private theorem infinitely_available [Countable V] (anc : V → V → Prop)
    (label : V → Option ℕ) (B : Set V) (hB : B.Infinite)
    (hunique : ∀ v u w i, anc u v → anc w v →
      label u = some i → label w = some i → u = w) :
    1 / 2 ≤ markingMeasure V {x | {v ∈ B | ∀ u, anc u v → ¬ marked label x u}.Infinite} := by
  classical
  let a := hB.natEmbedding B
  let D (n : ℕ) : Set (V → ℕ → Bool) := {x | ∀ u, anc u (a n) → ¬ marked label x u}
  obtain ⟨C, N, hC, hmass, hN, hs⟩ := essential_tail_union (μ := markingMeasure V)
    D (fun _ ↦ available_measurable _ _ _) (1 / 2) (fun n ↦ available_measure _ _ _ (hunique (a n)))
  have hnull : markingMeasure V (⋃ n, N n) = 0 := measure_iUnion_null fun n ↦ (hN n).2
  have hmass' : markingMeasure V (C \ (⋃ n, N n)) = markingMeasure V C :=
    measure_sdiff_null hnull
  rw [← hmass'] at hmass
  apply hmass.trans (measure_mono ?_)
  intro x hx
  apply infinite_of_hits_beyond (Subtype.val_injective.comp a.injective)
  intro n
  obtain ⟨m, hm, hD⟩ := hs x hx.1 (fun k h ↦ hx.2 (mem_iUnion.mpr ⟨k, h⟩)) n
  exact ⟨m, hm, (a m).property, hD⟩

/-- A fixed infinite set of rows has infinitely many hits almost surely
for any specified non-null measurable row event. -/
private theorem ae_infinite_row_hits {I X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (B : Set I) (hB : B.Infinite)
    (D : Set X) (hD : MeasurableSet D) (hpos : μ D ≠ 0) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : I ↦ μ), {i ∈ B | x i ∈ D}.Infinite := by
  classical
  let a (n : ℕ) : I := (hB.natEmbedding B n).val
  have hainj : Function.Injective a := Subtype.val_injective.comp (hB.natEmbedding B).injective
  let M := Measure.infinitePi (fun _ : I ↦ μ)
  let S (n : ℕ) : Set (I → X) := (fun x : I → X ↦ x (a n)) ⁻¹' D
  have hm (n : ℕ) : MeasurableSet (S n) := measurable_pi_apply (a n) hD
  have hmass (n : ℕ) : M (S n) = μ D :=
    (measurePreserving_eval_infinitePi (fun _ : I ↦ μ) (a n)).measure_preimage hD.nullMeasurableSet
  have hinj : iIndepFun (fun n (x : I → X) ↦ x (a n)) M := by
    have h : iIndepFun (fun n (x : I → X) ↦ x n) M := by
      simpa only [id_eq] using (iIndepFun_infinitePi (P := fun _ : I ↦ μ)
        (X := fun _ ↦ id) (fun _ ↦ measurable_id))
    exact h.precomp hainj
  have hind : iIndepSet S M := (iIndepSet_iff_meas_biInter hm).mpr
    (fun s ↦ hinj.measure_inter_preimage_eq_mul s (fun _ _ ↦ hD))
  have hsum : (∑' n, M (S n)) = ∞ := by
    simp_rw [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hfull : M (limsup S atTop) = 1 := measure_limsup_eq_one hm hind hsum
  have hmeas : MeasurableSet (limsup S atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter]
    simp only [iSup_eq_iUnion]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hm m
  have hall : ∀ᵐ x ∂M, x ∈ limsup S atTop := by
    apply ae_iff.mpr
    rw [← Set.compl_ofPred, Set.ofPred_mem_eq, measure_compl hmeas (measure_ne_top _ _),
      measure_univ, hfull, tsub_self]
  filter_upwards [hall] with x hx
  apply infinite_of_hits_beyond hainj
  intro n
  have hout := mem_limsup_iff_frequently_mem.mp hx
  obtain ⟨m, hm, hv⟩ := frequently_atTop.1 hout n
  exact ⟨m, hm, (hB.natEmbedding B m).property, hv⟩

/-- With a countable collection of possible rows, an infinite set of
candidates in a labelled antichain retains infinitely many vertices with
probability at least 1/2. The null section is computed after freezing all
rows outside the labelled antichain. -/
theorem retained_infinite_measure [Countable V] (anc : V → V → Prop)
    (label : V → Option ℕ) (i : ℕ) (hinf : {v | label v = some i}.Infinite)
    (hanti : ∀ v w, label v = some i → label w = some i → ¬ anc v w)
    (hunique : ∀ v u w j, anc u v → anc w v →
      label u = some j → label w = some j → u = w) :
    ∃ D : Set (V → ℕ → Bool), MeasurableSet D ∧ 1 / 2 ≤ markingMeasure V D ∧
      ∀ x ∈ D, (retained anc label x ∩ {v | label v = some i}).Infinite := by
  classical
  let B : Set V := {v | label v = some i}
  let avail (x : V → ℕ → Bool) : Set V := {v ∈ B | ∀ u, anc u v → ¬ marked label x u}
  let kept (x : V → ℕ → Bool) : Set V := retained anc label x ∩ B
  let availEvent := {x | (avail x).Infinite}
  let goodEvent := {x | (kept x).Infinite}
  have hmAvail : MeasurableSet availEvent := by
    apply measurableSet_infinite_values
    intro v
    by_cases h : v ∈ B
    · simpa only [avail, mem_ofPred_eq, h, true_and] using available_measurable anc label v
    · simp [avail, h]
  have hmGood : MeasurableSet goodEvent := by
    apply measurableSet_infinite_values
    intro v
    by_cases h : v ∈ B
    · have heq : {x | v ∈ kept x} = {x | marked label x v} ∩
          {x | ∀ u, anc u v → ¬ marked label x u} := by
        ext x
        simp [kept, retained, h]
      rw [heq]
      exact (measurableSet_marked _ _).inter (available_measurable _ _ _)
    · simp [kept, h]
  let bad := availEvent \ goodEvent
  have hmBad : MeasurableSet bad := hmAvail.diff hmGood
  let e : (↥Bᶜ ⊕ B) ≃ V := (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl B)
  let p := MeasurableEquiv.piCongrLeft (fun _ : V ↦ ℕ → Bool) e
  let c := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥Bᶜ ⊕ B ↦ ℕ → Bool)).symm
  let f : (↥Bᶜ → ℕ → Bool) × (B → ℕ → Bool) → (V → ℕ → Bool) := p ∘ c
  have hpres : MeasurePreserving f ((markingMeasure ↥Bᶜ).prod (markingMeasure B))
      (markingMeasure V) :=
    (show MeasurePreserving p _ _ from ⟨p.measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : V ↦ fairCantor) e⟩).comp
      (product_rows_sum fairCantor)
  have hleft (a : ↥Bᶜ → ℕ → Bool) (b : B → ℕ → Bool) (v : ↥Bᶜ) :
      f (a,b) v.1 = a v := by
    exact Equiv.piCongrLeft_sumInl (fun _ : V ↦ ℕ → Bool) e a b v
  have hright (a : ↥Bᶜ → ℕ → Bool) (b : B → ℕ → Bool) (v : B) :
      f (a,b) v.1 = b v := by
    exact Equiv.piCongrLeft_sumInr (fun _ : V ↦ ℕ → Bool) e a b v
  have hnull : markingMeasure V bad = 0 := by
    rw [← hpres.measure_preimage hmBad.nullMeasurableSet]
    apply Measure.measure_prod_null_of_ae_null (hpres.measurable hmBad)
    filter_upwards with a
    change markingMeasure B (Prod.mk a ⁻¹' (f ⁻¹' bad)) = 0
    let B₀ : Set B := {v | ∀ u : ↥Bᶜ, anc u.1 v.1 →
      ¬ ∃ j, label u.1 = some j ∧ bitPrefix (j+2) (a u) = fun _ ↦ true}
    have hA (b : B → ℕ → Bool) (v : B) :
        v ∈ B₀ ↔ v.1 ∈ avail (f (a,b)) := by
      constructor
      · intro hv
        refine ⟨v.property, fun u hu hm ↦ ?_⟩
        have hb : u ∉ B := fun h ↦ hanti u v h v.property hu
        obtain ⟨j, hj, hm⟩ := hm
        exact hv ⟨u,hb⟩ hu ⟨j, hj, hleft a b ⟨u,hb⟩ ▸ hm⟩
      · intro hv u hu
        rintro ⟨j, hj, hm⟩
        exact hv.2 u hu ⟨j, hj, (hleft a b u).symm ▸ hm⟩
    have hB₀ (b : B → ℕ → Bool) :
        Subtype.val '' B₀ = avail (f (a,b)) := by
      ext v
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (hA b v).mp hv
      · intro hv
        exact ⟨⟨v, hv.1⟩, (hA b ⟨v, hv.1⟩).mpr hv, rfl⟩
    suffices hb : ∀ᵐ b ∂markingMeasure B, f (a,b) ∉ bad by
      have h := ae_iff.mp hb
      change markingMeasure B {b | f (a,b) ∈ bad} = 0
      simpa only [not_not] using h
    by_cases hInf : B₀.Infinite
    · let row : Set (ℕ → Bool) := bitPrefix (i+2) ⁻¹' {fun _ ↦ true}
      have hrow : MeasurableSet row :=
        (measurableSet_singleton _).preimage (measurable_bitPrefix _)
      have hpos : fairCantor row ≠ 0 := by
        change fairCantor (bitPrefix (i+2) ⁻¹' {fun _ ↦ true}) ≠ 0
        rw [fairCantor_prefix_mass]
        exact pow_ne_zero _ (by norm_num)
      filter_upwards [ae_infinite_row_hits fairCantor B₀ hInf row hrow hpos] with b hb
      intro hbad
      apply hbad.2
      apply (hb.image Subtype.val_injective.injOn).mono
      rintro _ ⟨v, hv, rfl⟩
      have hav := (hA b v).mp hv.1
      exact ⟨⟨⟨i, v.property, (hright a b v).symm ▸ hv.2⟩, hav.2⟩, v.property⟩
    · refine ae_of_all _ (fun b hbad ↦ ?_)
      apply hbad.1
      rw [← hB₀ b]
      exact (not_infinite.mp hInf).image _
  have hmass := infinitely_available anc label B hinf hunique
  refine ⟨goodEvent, hmGood, hmass.trans ?_, fun _ h ↦ h⟩
  apply measure_mono_ae
  have haen : ∀ᵐ x ∂markingMeasure V, x ∉ bad := ae_iff.mpr (by simpa using hnull)
  filter_upwards [haen] with x hx hAvail
  exact Classical.byContradiction fun hGood ↦ hx ⟨hAvail, hGood⟩

end Marking

#print axioms retained_antichain
#print axioms available_measure
#print axioms retained_infinite_measure

end Erdos601
