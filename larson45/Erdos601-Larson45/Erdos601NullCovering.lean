import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Order.IsLUB
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Measure certificates for the Erdős 601 null-covering argument

This file formalizes the essential-tail-union lemma, certificate induction,
the order-type bounds from cofinally many successful blocks, and extraction
of an outcome under the null-covering hypothesis. It also checks the
antichain and one-bad-slice assertions for depth-by-depth pruning.

The certificate induction here is independent of the graph construction.
`Erdos601Theorem.lean` supplies the base certificates and block
decompositions and proves the manuscript's main theorem.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Erdos601

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A countable subunion that contains the entire family almost everywhere,
where the null exceptional set may depend on the member of the family. -/
theorem essential_countable_union {ι : Type*} (D : ι → Set Ω)
    (hD : ∀ i, MeasurableSet (D i)) :
    ∃ S : Set ι, S.Countable ∧ ∀ i, D i ≤ᵐ[μ] ⋃ j ∈ S, D j := by
  classical
  let M : Set ℝ≥0∞ := {v | ∃ S : Set ι, S.Countable ∧ v = μ (⋃ j ∈ S, D j)}
  have hM : M.Nonempty := ⟨0, ∅, countable_empty, by simp⟩
  obtain ⟨a, _, ha, hm⟩ := exists_seq_tendsto_sSup hM (OrderTop.bddAbove M)
  choose S hSc haS using hm
  let C := ⋃ n : ℕ, S n
  have hCc : C.Countable := countable_iUnion hSc
  have hmeas (T : Set ι) (hT : T.Countable) : MeasurableSet (⋃ j ∈ T, D j) :=
    MeasurableSet.biUnion hT (fun j _ ↦ hD j)
  have hup : sSup M ≤ μ (⋃ j ∈ C, D j) := by
    apply isClosed_Iic.mem_of_tendsto ha
    exact Eventually.of_forall fun n ↦ mem_Iic.mpr <| by
      rw [haS n]
      exact measure_mono (biUnion_mono (subset_iUnion S n) (fun _ _ ↦ Subset.rfl))
  refine ⟨C, hCc, fun i ↦ ?_⟩
  have hinsert : μ (⋃ j ∈ insert i C, D j) ∈ M :=
    ⟨insert i C, hCc.insert i, rfl⟩
  have hle : μ ((⋃ j ∈ C, D j) ∪ D i) ≤ μ (⋃ j ∈ C, D j) := by
    rw [union_comm, ← biUnion_insert]
    exact (le_sSup hinsert).trans hup
  have hae := ae_eq_of_subset_of_measure_ge subset_union_left hle
    (hmeas C hCc).nullMeasurableSet (measure_ne_top μ _)
  exact union_ae_eq_left_iff_ae_subset.mp hae.symm

/-- A positive measurable certificate for membership in unboundedly many
events, with one measurable null exception per tail. -/
theorem essential_tail_union {ι : Type*} [LinearOrder ι] [Nonempty ι]
    (D : ι → Set Ω) (hD : ∀ i, MeasurableSet (D i))
    (ε : ℝ≥0∞) (hε : ∀ i, ε ≤ μ (D i)) :
    ∃ B : Set Ω, ∃ N : ι → Set Ω,
      MeasurableSet B ∧ ε ≤ μ B ∧
      (∀ i, MeasurableSet (N i) ∧ μ (N i) = 0) ∧
      ∀ x ∈ B, (∀ i, x ∉ N i) → ∀ i, ∃ j, i ≤ j ∧ x ∈ D j := by
  classical
  have localUnion (i : ι) := essential_countable_union (μ := μ)
    (fun j : Ici i ↦ D j) (fun j ↦ hD j)
  choose S hSc hS using localUnion
  let U (i : ι) := ⋃ j ∈ S i, D j
  have hUm (i : ι) : MeasurableSet (U i) :=
    MeasurableSet.biUnion (hSc i) (fun j _ ↦ hD j)
  have hUε (i : ι) : ε ≤ μ (U i) :=
    (hε i).trans (measure_mono_ae (hS i ⟨i, le_rfl⟩))
  have hUanti {i j : ι} (hij : i ≤ j) : U j ≤ᵐ[μ] U i := by
    let _ : Countable (S j) := (hSc j).to_subtype
    have h : ∀ᵐ x ∂μ, ∀ k : S j, x ∈ D (k.val : Ici j) → x ∈ U i :=
      ae_all_iff.mpr fun k ↦ hS i ⟨k.val, hij.trans k.val.property⟩
    filter_upwards [h] with x hx
    change x ∈ U j → x ∈ U i
    intro hmem
    obtain ⟨k, hk, hDk⟩ := mem_iUnion₂.mp hmem
    exact hx ⟨k, hk⟩ hDk
  let T := range (fun i ↦ μ (U i))
  obtain ⟨a, _, ha, ham⟩ := exists_seq_tendsto_sInf
    (range_nonempty (fun i ↦ μ (U i))) (OrderBot.bddBelow T)
  choose j hj using ham
  let k : ℕ → ι := Nat.rec (j 0) (fun n prev ↦ max prev (j (n+1)))
  have hkMono : Monotone k := monotone_nat_of_le_succ (fun n ↦ le_max_left _ _)
  have hjk (n : ℕ) : j n ≤ k n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  let B := ⋂ n, U (k n)
  have hBm : MeasurableSet B := MeasurableSet.iInter (fun n ↦ hUm (k n))
  have hBmeasure : μ B = ⨅ n, μ (U (k n)) := by
    apply measure_iInter_of_ae_antitone (hsm := fun n ↦ (hUm (k n)).nullMeasurableSet)
      (hfin := ⟨0, measure_ne_top μ _⟩)
    change ∀ᵐ x ∂μ, ∀ n m : ℕ, n ≤ m → x ∈ U (k m) → x ∈ U (k n)
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    by_cases hnm : n ≤ m
    · filter_upwards [hUanti (hkMono hnm)] with x hx using fun _ ↦ hx
    · exact Eventually.of_forall (fun _ h ↦ (hnm h).elim)
  have hBε : ε ≤ μ B := by
    rw [hBmeasure]
    exact le_iInf (fun n ↦ hUε (k n))
  have hBinf : μ B ≤ sInf T := by
    apply isClosed_Ici.mem_of_tendsto ha
    apply Eventually.of_forall
    intro n
    rw [mem_Ici, ← hj n]
    exact (measure_mono (iInter_subset _ n)).trans (measure_mono_ae (hUanti (hjk n)))
  have hBsub (i : ι) : B ≤ᵐ[μ] U i := by
    rcases em (∃ n : ℕ, i ≤ k n) with h | h
    · obtain ⟨n, hn⟩ := h
      exact (iInter_subset (fun n ↦ U (k n)) n).eventuallyLE.trans (hUanti hn)
    · have haux : ∀ᵐ x ∂μ, ∀ n, x ∈ U i → x ∈ U (k n) :=
        ae_all_iff.mpr fun n ↦ hUanti (le_of_not_ge (fun hn ↦ h ⟨n, hn⟩))
      have hUiB : U i ≤ᵐ[μ] B := by
        filter_upwards [haux] with x hx
        change x ∈ U i → x ∈ B
        exact fun hm ↦ mem_iInter.mpr (fun n ↦ hx n hm)
      exact (ae_eq_of_ae_subset_of_measure_ge hUiB
        (hBinf.trans (sInf_le (mem_range_self i))) (hUm i).nullMeasurableSet
        (measure_ne_top μ _)).symm.le
  refine ⟨B, fun i ↦ B \ U i, hBm, hBε,
    fun i ↦ ⟨hBm.diff (hUm i), ae_le_set.mp (hBsub i)⟩, ?_⟩
  intro x hx hN i
  have hmem : x ∈ U i := by
    by_contra hnot
    exact hN i ⟨hx, hnot⟩
  obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hmem
  exact ⟨j, j.property, hj⟩

/-- Combine the certificates of the child blocks. The disjoint sum of index
types accounts for both the new exceptions and each child's exceptions. -/
theorem aggregate_certificates {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {E : ι → Type*} (D : ι → Set Ω) (N : (i : ι) → E i → Set Ω)
    (good : ι → Ω → Prop) (ε : ℝ≥0∞)
    (hD : ∀ i, MeasurableSet (D i)) (hε : ∀ i, ε ≤ μ (D i))
    (hN : ∀ i j, MeasurableSet (N i j) ∧ μ (N i j) = 0)
    (hgood : ∀ i x, x ∈ D i → (∀ j, x ∉ N i j) → good i x) :
    ∃ B : Set Ω, ∃ F : (ι ⊕ (Σ i, E i)) → Set Ω,
      MeasurableSet B ∧ ε ≤ μ B ∧
      (∀ j, MeasurableSet (F j) ∧ μ (F j) = 0) ∧
      ∀ x ∈ B, (∀ j, x ∉ F j) → ∀ i, ∃ j, i ≤ j ∧ good j x := by
  obtain ⟨B, M, hB, hBε, hM, hhit⟩ := essential_tail_union D hD ε hε
  let F : (ι ⊕ (Σ i, E i)) → Set Ω
    | .inl i => M i
    | .inr ⟨i, j⟩ => N i j
  refine ⟨B, F, hB, hBε, ?_, ?_⟩
  · rintro (i | ⟨i, j⟩)
    · exact hM i
    · exact hN i j
  · intro x hx hF i
    obtain ⟨j, hij, hxj⟩ := hhit x hx (fun k ↦ hF (.inl k)) i
    exact ⟨j, hij, hgood j x hxj (fun k ↦ hF (.inr ⟨j, k⟩))⟩

section DepthSelection

variable {V : Type*}

/-- Vertices available before a given stage of depth-by-depth selection. -/
def depthAvailable (ancestor : V → V → Prop) (pick : ℕ → Set V → Set V) : ℕ → Set V
  | 0 => univ
  | n + 1 => depthAvailable ancestor pick n \
      {v | ∃ u ∈ pick n (depthAvailable ancestor pick n), ancestor u v}

/-- For every sequence of slices, selecting within the current depth and
removing descendants produces an antichain. -/
theorem depth_selection_antichain (ancestor : V → V → Prop) (depth : V → ℕ)
    (pick : ℕ → Set V → Set V)
    (hdepth : ∀ {u v}, ancestor u v → depth u < depth v)
    (hpick : ∀ n S, pick n S ⊆ S ∩ {v | depth v = n}) :
    ∀ u ∈ (⋃ n, pick n (depthAvailable ancestor pick n)),
      ∀ v ∈ (⋃ n, pick n (depthAvailable ancestor pick n)), ¬ ancestor u v := by
  have hanti : Antitone (depthAvailable ancestor pick) :=
    antitone_nat_of_succ_le fun _ ↦ sdiff_subset
  intro u hu v hv h
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  obtain ⟨j, hj⟩ := mem_iUnion.mp hv
  have hui := hpick i _ hi
  have hvj := hpick j _ hj
  have hij := hdepth h
  have hdi : depth u = i := hui.2
  have hdj : depth v = j := hvj.2
  rw [hdi, hdj] at hij
  have hrem : v ∈ depthAvailable ancestor pick (i + 1) :=
    hanti (Nat.succ_le_of_lt hij) hvj.1
  exact hrem.2 ⟨u, hi, h⟩

/-- At a fixed depth, at most one of two disjoint slices can prune an
uncountable set of candidates down to a countable set. -/
theorem uncountable_survivors_of_disjoint_slices
    (ancestor : V → V → Prop) (depth : V → ℕ) (n : ℕ) (S L R : Set V)
    (hS : ¬ S.Countable)
    (hL : L ⊆ {v | depth v = n}) (hR : R ⊆ {v | depth v = n})
    (hdisj : Disjoint L R)
    (huniq : ∀ {u v w}, depth u = n → depth v = n →
      ancestor u w → ancestor v w → u = v) :
    ¬ (S \ {w | ∃ u ∈ L, ancestor u w}).Countable ∨
    ¬ (S \ {w | ∃ v ∈ R, ancestor v w}).Countable := by
  classical
  by_contra! hbad
  apply hS ((hbad.1.union hbad.2).mono ?_)
  intro w hw
  by_cases hrem : ∃ u ∈ L, ancestor u w
  · right
    refine ⟨hw, ?_⟩
    rintro ⟨v, hv, hvw⟩
    obtain ⟨u, hu, huw⟩ := hrem
    have heq := huniq (hL hu) (hR hv) huw hvw
    exact Set.disjoint_left.mp hdisj hu (heq.symm ▸ hv)
  · exact Or.inl ⟨hw, hrem⟩

end DepthSelection

/-- The dyadic union bound used at the uncountable base stage. Each bad
event here is the event of first failure at the indicated stage. -/
theorem measure_avoiding_dyadic_failures [IsProbabilityMeasure μ] (e : ℕ)
    (bad : ℕ → Set Ω) (hm : ∀ d < e, MeasurableSet (bad d))
    (hbad : ∀ d < e, μ (bad d) ≤ (1 / 2 : ℝ≥0∞) ^ (d + 2)) :
    (1 / 2 : ℝ≥0∞) ≤ μ (⋃ d ∈ Finset.range e, bad d)ᶜ := by
  let h : ℝ≥0∞ := 1 / 2
  have hhalf : h + h = 1 := by
    simp [h, one_div, ← two_mul, ENNReal.mul_inv_cancel]
  have hsplit (n : ℕ) : h ^ (n+2) + h ^ (n+2) = h ^ (n+1) := by
    rw [show n+2 = (n+1)+1 by omega, pow_succ, ← mul_add, hhalf, mul_one]
  have hsum (n : ℕ) : (∑ d ∈ Finset.range n, h ^ (d+2)) + h ^ (n+1) = h := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, hsplit, ih]
  let U := ⋃ d ∈ Finset.range e, bad d
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion (Finset.range e).finite_toSet.countable
      (fun d hd ↦ hm d (Finset.mem_range.mp hd))
  have hμ : μ U ≤ h := calc
    μ U ≤ ∑ d ∈ Finset.range e, μ (bad d) := measure_biUnion_finset_le _ _
    _ ≤ ∑ d ∈ Finset.range e, h ^ (d+2) :=
      Finset.sum_le_sum (fun d hd ↦ hbad d (Finset.mem_range.mp hd))
    _ ≤ h := le_self_add.trans_eq (hsum e)
  change h ≤ μ Uᶜ
  rw [measure_compl hU (measure_ne_top _ _), measure_univ]
  exact ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ((add_le_add_left hμ h).trans_eq hhalf)

omit [IsFiniteMeasure μ] in
/-- Independent repetitions of a positive-measure event miss it on every
coordinate only on a null set. -/
theorem null_miss_all_coordinates [IsProbabilityMeasure μ] (B : Set Ω)
    (hB : MeasurableSet B) (hpos : μ B ≠ 0) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)) {x | ∀ n : ℕ, x n ∉ B} = 0 := by
  let ν := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let A (n : ℕ) : Set (ℕ → Ω) := (fun x : ℕ → Ω ↦ x n) ⁻¹' B
  have hAm (n : ℕ) : MeasurableSet (A n) := measurable_pi_apply n hB
  have hAmass (n : ℕ) : ν (A n) = μ B :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).measure_preimage hB.nullMeasurableSet
  have hindFun : iIndepFun (fun n (x : ℕ → Ω) ↦ x n) ν := by
    simpa only [id_eq] using
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
        (X := fun _ ↦ id) (fun _ ↦ measurable_id))
  have hind : iIndepSet A ν := (iIndepSet_iff_meas_biInter hAm).mpr
    (fun s ↦ hindFun.measure_inter_preimage_eq_mul s (fun _ _ ↦ hB))
  have hsum : (∑' n, ν (A n)) = ∞ := by
    simp_rw [hAmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hfull : ν (limsup A atTop) = 1 := measure_limsup_eq_one hAm hind hsum
  have hsub : limsup A atTop ⊆ ⋃ n, A n := by
    intro x hx
    by_contra hn
    apply mem_limsup_iff_frequently_mem.mp hx
    exact Eventually.of_forall (fun n hxn ↦ hn (mem_iUnion.mpr ⟨n, hxn⟩))
  have hunion : ν (⋃ n, A n) = 1 := by
    apply le_antisymm (by rw [← measure_univ (μ := ν)]; exact measure_mono (subset_univ _))
    exact hfull ▸ measure_mono hsub
  have heq : {x : ℕ → Ω | ∀ n : ℕ, x n ∉ B} = (⋃ n, A n)ᶜ := by
    ext x
    simp [A]
  rw [heq, measure_compl (MeasurableSet.iUnion hAm) (measure_ne_top _ _), hunion,
    measure_univ, tsub_self]

/-- Countably many independent Cantor samples can be reindexed as one
Cantor sample, with no change of measure. This applies to the fair coin. -/
theorem cantor_split_preserves_measure (bit : Measure Bool) [IsProbabilityMeasure bit] :
    ∃ split : (ℕ → Bool) → (ℕ → ℕ → Bool),
      MeasurePreserving split (Measure.infinitePi (fun _ : ℕ ↦ bit))
        (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ bit))) := by
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ Bool) Nat.pairEquiv.symm
  let split := MeasurableEquiv.curry ℕ ℕ Bool
  have hreindex : MeasurePreserving reindex
      (Measure.infinitePi (fun _ : ℕ ↦ bit))
      (Measure.infinitePi (fun _ : ℕ × ℕ ↦ bit)) :=
    ⟨reindex.measurable, Measure.infinitePi_map_piCongrLeft
      (fun _ : ℕ × ℕ ↦ bit) Nat.pairEquiv.symm⟩
  have hsplit : MeasurePreserving split
      (Measure.infinitePi (fun _ : ℕ × ℕ ↦ bit))
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ bit))) :=
    ⟨split.measurable, Measure.infinitePi_map_curry (fun _ _ : ℕ ↦ bit)⟩
  exact ⟨_, hsplit.comp hreindex⟩

/-- Turn a positive Cantor certificate into an outcome. The avoidance
hypothesis applies to the pullbacks of the exceptions on every coordinate,
plus the single event that no coordinate hits the positive set. -/
theorem cantor_positive_certificate_has_point {ι : Type*}
    (bit : Measure Bool) [IsProbabilityMeasure bit]
    (B : Set (ℕ → Bool)) (N : ι → Set (ℕ → Bool))
    (hB : MeasurableSet B)
    (hpos : Measure.infinitePi (fun _ : ℕ ↦ bit) B ≠ 0)
    (hN : ∀ i, MeasurableSet (N i) ∧ Measure.infinitePi (fun _ : ℕ ↦ bit) (N i) = 0)
    (avoid : ∀ E : Option (ℕ × ι) → Set (ℕ → Bool),
      (∀ j, Measure.infinitePi (fun _ : ℕ ↦ bit) (E j) = 0) →
      ∃ x, ∀ j, x ∉ E j) :
    ∃ x ∈ B, ∀ i, x ∉ N i := by
  let ν := Measure.infinitePi (fun _ : ℕ ↦ bit)
  obtain ⟨split, hs⟩ := cantor_split_preserves_measure bit
  let misses : Set (ℕ → ℕ → Bool) := {x | ∀ n, x n ∉ B}
  have hm_eq : misses = ⋂ n : ℕ, (fun x : ℕ → ℕ → Bool ↦ x n) ⁻¹' Bᶜ := by
    ext x
    simp [misses]
  have hm : MeasurableSet misses := by
    rw [hm_eq]
    exact MeasurableSet.iInter (fun n ↦ measurable_pi_apply n hB.compl)
  let E : Option (ℕ × ι) → Set (ℕ → Bool)
    | none => split ⁻¹' misses
    | some (n, i) => (fun x ↦ split x n) ⁻¹' N i
  have hnull : ∀ j, ν (E j) = 0 := by
    intro j
    rcases j with _ | ⟨n, i⟩
    · exact (hs.measure_preimage hm.nullMeasurableSet).trans
        (null_miss_all_coordinates B hB hpos)
    · exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n).comp hs)
        |>.measure_preimage (hN i).1.nullMeasurableSet |>.trans (hN i).2
  obtain ⟨x, hx⟩ := avoid E hnull
  have hhit : ∃ n, split x n ∈ B := by
    by_contra hn
    exact hx none (fun n hmem ↦ hn ⟨n, hmem⟩)
  obtain ⟨n, hn⟩ := hhit
  exact ⟨split x n, hn, fun i hi ↦ hx (some (n, i)) hi⟩

open scoped Cardinal

universe u

/-- The single-coordinate law of the fair-coin Cantor measure. -/
noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure fairCoin where
  measure_univ := by
    simp [fairCoin, one_div, ← two_mul, ENNReal.mul_inv_cancel]

@[simp] theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 1 / 2 := by
  cases b <;> norm_num [fairCoin, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]

/-- The first `n` coordinates of a Cantor outcome. -/
def bitPrefix (n : ℕ) (x : ℕ → Bool) : Fin n → Bool := fun i ↦ x i.val

/-- The fair-coin measure on Cantor space. -/
noncomputable def fairCantor : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairCoin)

instance : IsProbabilityMeasure fairCantor := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ fairCoin)))

/-- The Cantor null ideal consists of subsets of measurable null sets. -/
theorem fairCantor_null_iff {S : Set (ℕ → Bool)} : fairCantor S = 0 ↔
    ∃ B, S ⊆ B ∧ MeasurableSet B ∧ fairCantor B = 0 :=
  exists_measurable_superset_iff_measure_eq_zero.symm

theorem measurable_bitPrefix (n : ℕ) : Measurable (bitPrefix n) :=
  measurable_pi_lambda _ fun i ↦ measurable_pi_apply i.val

/-- Each prescribed prefix of length `n` has probability `2⁻ⁿ`. -/
theorem fairCantor_prefix_mass {n : ℕ} (p : Fin n → Bool) :
    fairCantor (bitPrefix n ⁻¹' {p}) = (1 / 2 : ℝ≥0∞)^n := by
  classical
  let f (i : ℕ) : Set Bool := if h : i < n then {p ⟨i, h⟩} else Set.univ
  have heq : bitPrefix n ⁻¹' {p} = (↑(Finset.range n) : Set ℕ).pi f := by
    ext x
    constructor
    · intro hx
      have hx' : bitPrefix n x = p := mem_singleton_iff.mp hx
      intro i hi
      have hn : i < n := Finset.mem_range.mp hi
      simp [f, hn, ← hx', bitPrefix]
    · intro hx
      apply mem_singleton_iff.mpr
      funext i
      have hi := hx i.val (Finset.mem_range.mpr i.isLt)
      simpa [f, i.isLt, bitPrefix] using hi
  rw [heq, fairCantor, Measure.infinitePi_pi (fun _ : ℕ ↦ fairCoin) (fun _ _ ↦ trivial)]
  have hp : (∏ i ∈ Finset.range n, fairCoin (f i)) =
      ∏ _ ∈ Finset.range n, (1 / 2 : ℝ≥0∞) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [f, Finset.mem_range.mp hi]
  rw [hp, Finset.prod_const, Finset.card_range]

/-- If every fixed past permits at most one failing next pattern, the
probability of failure is at most the probability of one next pattern. -/
theorem fairCantor_unique_extension_bound (a b : ℕ) (fail : (Fin (a+b) → Bool) → Prop)
    (huniq : ∀ p t₁ t₂, fail (Fin.append p t₁) → fail (Fin.append p t₂) → t₁ = t₂) :
    fairCantor {x | fail (bitPrefix (a+b) x)} ≤ (1 / 2 : ℝ≥0∞)^b := by
  classical
  let bad (p : Fin a → Bool) : Set (ℕ → Bool) :=
    if h : ∃ t, fail (Fin.append p t) then bitPrefix (a+b) ⁻¹' {Fin.append p h.choose}
    else ∅
  have hsub : {x | fail (bitPrefix (a+b) x)} ⊆ ⋃ p, bad p := by
    intro x hx
    let p := bitPrefix a x
    let t (i : Fin b) := x (a + i.val)
    have hjoin : Fin.append p t = bitPrefix (a+b) x :=
      Fin.append_castAdd_natAdd (f := bitPrefix (a+b) x)
    have ht : fail (Fin.append p t) := hjoin ▸ hx
    have hex : ∃ t, fail (Fin.append p t) := ⟨t, ht⟩
    apply mem_iUnion.mpr
    refine ⟨p, ?_⟩
    change x ∈ (if h : ∃ t, fail (Fin.append p t) then
      bitPrefix (a+b) ⁻¹' {Fin.append p h.choose} else ∅)
    rw [dif_pos hex]
    exact mem_singleton_iff.mpr (hjoin.symm.trans (congrArg (Fin.append p) (huniq p t hex.choose ht hex.choose_spec)))
  have hmass (p : Fin a → Bool) : fairCantor (bad p) ≤ (1 / 2 : ℝ≥0∞)^(a+b) := by
    by_cases h : ∃ t, fail (Fin.append p t)
    · simp only [bad, dif_pos h, fairCantor_prefix_mass, le_refl]
    · simp [bad, h]
  calc
    fairCantor {x | fail (bitPrefix (a+b) x)} ≤ fairCantor (⋃ p, bad p) := measure_mono hsub
    _ ≤ ∑ p, fairCantor (bad p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin a → Bool, (1 / 2 : ℝ≥0∞)^(a+b) := Finset.sum_le_sum fun p _ ↦ hmass p
    _ = (1 / 2 : ℝ≥0∞)^b := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc, ← mul_pow]
      simp [one_div, ENNReal.mul_inv_cancel]

private theorem fairCantor_singleton_null (x : ℕ → Bool) :
    (Measure.infinitePi (fun _ : ℕ ↦ fairCoin)) {x} = 0 := by
  rw [Measure.infinitePi_singleton]
  simp only [fairCoin_singleton]
  rw [ENNReal.tprod_eq_iInf_prod (fun _ ↦ by norm_num : ∀ _ : ℕ, (1 / 2 : ℝ≥0∞) ≤ 1)]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))
  apply Eventually.of_forall
  intro n
  simpa using (iInf_le (fun s : Finset ℕ ↦ ∏ _ ∈ s, (1 / 2 : ℝ≥0∞)) (Finset.range n))

private def cantorNullCoverSizes (bit : Measure Bool) [IsProbabilityMeasure bit] :
    Set Cardinal.{u} :=
  {c | ∃ (ι : Type u) (E : ι → Set (ℕ → Bool)), #ι = c ∧
    (∀ i, Measure.infinitePi (fun _ : ℕ ↦ bit) (E i) = 0) ∧ (⋃ i, E i) = univ}

/-- The infimum of the cardinalities of indexed null covers of Cantor space.
For a fair-coin measure on `Bool`, this is `cov(𝒩)`. -/
noncomputable def cantorCovNull (bit : Measure Bool) [IsProbabilityMeasure bit] :
    Cardinal.{u} := sInf (cantorNullCoverSizes bit)

/-- The null-covering cardinal is greater than the cardinal of the naturals. -/
private theorem aleph0_lt_cantorCovNull (bit : Measure Bool) [IsProbabilityMeasure bit]
    (hne : (cantorNullCoverSizes.{u} bit).Nonempty) :
    ℵ₀ < cantorCovNull.{u} bit := by
  apply lt_of_lt_of_le (Order.lt_succ ℵ₀)
  apply le_csInf hne
  rintro c ⟨ι, E, rfl, hE, hcov⟩
  apply (Order.succ_le_iff).2
  by_contra! hcount
  have : Countable ι := Cardinal.mk_le_aleph0_iff.mp hcount
  have hnull : Measure.infinitePi (fun _ : ℕ ↦ bit) (⋃ i, E i) = 0 :=
    measure_iUnion_null hE
  simp [hcov] at hnull

/-- In the fair-coin case the covering cardinal is defined by a nonempty
collection of covers, and every such cover is uncountable. -/
theorem aleph0_lt_fairCantorCovNull : ℵ₀ < cantorCovNull.{u} fairCoin := by
  apply aleph0_lt_cantorCovNull
  let E (x : ULift.{u} (ℕ → Bool)) : Set (ℕ → Bool) := {x.down}
  refine ⟨_, ⟨ULift.{u} (ℕ → Bool), E, rfl, fun x ↦ fairCantor_singleton_null x.down, ?_⟩⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨ULift.up x, rfl⟩

/-- A positive Borel set has a point outside any family of Borel null sets
of size below the Cantor null-covering cardinal. -/
theorem cantor_positive_set_avoids_small_null_family {ι : Type u}
    (bit : Measure Bool) [IsProbabilityMeasure bit]
    (B : Set (ℕ → Bool)) (N : ι → Set (ℕ → Bool))
    (hB : MeasurableSet B)
    (hpos : Measure.infinitePi (fun _ : ℕ ↦ bit) B ≠ 0)
    (hN : ∀ i, MeasurableSet (N i) ∧ Measure.infinitePi (fun _ : ℕ ↦ bit) (N i) = 0)
    (hsmall : #ι < cantorCovNull.{u} bit) : ∃ x ∈ B, ∀ i, x ∉ N i := by
  apply cantor_positive_certificate_has_point bit B N hB hpos hN
  intro E hE
  let c := max (ℵ₀ : Cardinal.{u}) #ι
  have hinf : ℵ₀ ≤ c := le_max_left _ _
  have hprod : #(ℕ × ι) ≤ c := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    calc
      ℵ₀ * #ι ≤ c * c := mul_le_mul' hinf (le_max_right _ _)
      _ = c := Cardinal.mul_eq_self hinf
  have hsize : #(Option (ℕ × ι)) ≤ c := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_le_of_le hinf hprod (Cardinal.one_le_aleph0.trans hinf)
  by_contra! hcover
  have hcover' : (⋃ j, E j) = univ := by
    ext x
    simpa only [mem_iUnion, mem_univ, iff_true] using hcover x
  have hc : #(Option (ℕ × ι)) ∈ cantorNullCoverSizes.{u} bit :=
    ⟨_, E, rfl, hE, hcover'⟩
  have hmin : cantorCovNull.{u} bit ≤ #(Option (ℕ × ι)) := csInf_le (OrderBot.bddBelow _) hc
  exact (max_lt (aleph0_lt_cantorCovNull bit ⟨_, hc⟩) hsmall).not_ge (hmin.trans hsize)

/-- A uniform infinite bound persists when a node adds its own exceptions
and collects the exceptions of all its children. -/
private theorem aggregate_exception_bound {ι : Type u} {E : ι → Type u}
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hι : #ι ≤ κ) (hE : ∀ i, #(E i) ≤ κ) :
    #(ι ⊕ (Σ i, E i)) ≤ κ := by
  have hsigma : #(Σ i, E i) ≤ κ := calc
    #(Σ i, E i) = Cardinal.sum (fun i ↦ #(E i)) := Cardinal.mk_sigma E
    _ ≤ Cardinal.sum (fun _ : ι ↦ κ) := Cardinal.sum_le_sum _ _ hE
    _ = #ι * κ := Cardinal.sum_const' ι κ
    _ ≤ κ * κ := mul_le_mul' hι le_rfl
    _ = κ := Cardinal.mul_eq_self hκ
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_le_of_le hκ hι hsigma

/-- A measure certificate with an explicit bound on its exception family. -/
structure NullCertificate (μ : Measure Ω) (κ : Cardinal.{u}) (ε : ℝ≥0∞)
    (good : Ω → Prop) where
  positive : Set Ω
  Index : Type u
  nullSet : Index → Set Ω
  measurable_positive : MeasurableSet positive
  measure_positive : ε ≤ μ positive
  small : #Index ≤ κ
  null : ∀ i, MeasurableSet (nullSet i) ∧ μ (nullSet i) = 0
  sound : ∀ x ∈ positive, (∀ i, x ∉ nullSet i) → good x

/-- Lift the certificate of each child to its parent, assuming that the
parent's property follows from cofinally many successful children. -/
theorem wellFounded_null_certificates {T : Type*} (r : T → T → Prop)
    (hr : WellFounded r) (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (ε : ℝ≥0∞)
    (good : T → Ω → Prop)
    (step : ∀ t, Nonempty (NullCertificate μ κ ε (good t)) ∨
      ∃ (I : Type u) (_ : LinearOrder I) (_ : Nonempty I) (child : I → T),
        #I ≤ κ ∧ (∀ i, r (child i) t) ∧
        (∀ x, (∀ i, ∃ j, i ≤ j ∧ good (child j) x) → good t x)) :
    ∀ t, Nonempty (NullCertificate μ κ ε (good t)) := by
  classical
  intro t
  induction t using hr.induction with
  | h t ih =>
    rcases step t with hbase | ⟨I, order, nonempty, child, hI, hlt, hstep⟩
    · exact hbase
    let C (i : I) := Classical.choice (ih (child i) (hlt i))
    obtain ⟨B, N, hB, hBε, hN, hgood⟩ := aggregate_certificates
      (fun i ↦ (C i).positive) (fun i ↦ (C i).nullSet) (fun i ↦ good (child i)) ε
      (fun i ↦ (C i).measurable_positive) (fun i ↦ (C i).measure_positive)
      (fun i ↦ (C i).null) (fun i ↦ (C i).sound)
    exact ⟨⟨B, _, N, hB, hBε,
      aggregate_exception_bound κ hκ hI (fun i ↦ (C i).small), hN,
      fun x hx havoid ↦ hstep x (hgood x hx havoid)⟩⟩

/-- Apply the null-covering hypothesis to the finished certificate. -/
theorem NullCertificate.exists_good (bit : Measure Bool) [IsProbabilityMeasure bit]
    {κ : Cardinal.{u}} {ε : ℝ≥0∞} {good : (ℕ → Bool) → Prop}
    (C : NullCertificate (Measure.infinitePi (fun _ : ℕ ↦ bit)) κ ε good)
    (hε : 0 < ε) (hκ : κ < cantorCovNull.{u} bit) : ∃ x, good x := by
  obtain ⟨x, hx, havoid⟩ := cantor_positive_set_avoids_small_null_family bit C.positive C.nullSet
    C.measurable_positive (ne_of_gt (hε.trans_le C.measure_positive)) C.null (C.small.trans_lt hκ)
  exact ⟨x, C.sound x hx havoid⟩

section OrdinalBlocks

open Ordinal
open scoped Ordinal

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Order type in the inherited vertex order. -/
noncomputable def inheritedType (S : Set V) : Ordinal.{u} :=
  Ordinal.type ((· < ·) : S → S → Prop)

/-- The consecutive block starting at ordinal coordinate `a`, of length `b`. -/
def ordinalBlock (V : Type u) [LinearOrder V] [WellFoundedLT V]
    (a b : Ordinal.{u}) : Set V :=
  {v | a ≤ Ordinal.typein (α := V) LT.lt v ∧ Ordinal.typein (α := V) LT.lt v < a + b}

/-- A block contained in the vertex order has its prescribed inherited type. -/
theorem ordinalBlock_type (a b : Ordinal.{u})
    (hab : a + b ≤ typeLT V) : inheritedType (ordinalBlock V a b) = b := by
  classical
  let pos := Ordinal.typein (α := V) LT.lt
  let bpos := Ordinal.typein (α := b.ToType) LT.lt
  let f (x : b.ToType) : ordinalBlock V a b := by
    have hx := Ordinal.typein_lt_self x
    have hlt := ((add_lt_add_iff_left a).2 hx).trans_le hab
    refine ⟨Ordinal.enum LT.lt ⟨a + bpos x, hlt⟩, ?_⟩
    change a ≤ pos _ ∧ pos _ < a + b
    rw [Ordinal.typein_enum]
    exact ⟨le_self_add, (add_lt_add_iff_left a).2 hx⟩
  have hpos (x : b.ToType) : pos (f x) = a + bpos x := by simp [f, pos]
  have hlt (x y : b.ToType) : f x < f y ↔ x < y := by
    change (f x).1 < (f y).1 ↔ x < y
    rw [← Ordinal.typein_lt_typein (α := V) LT.lt, hpos, hpos, add_lt_add_iff_left,
      Ordinal.typein_lt_typein]
  have hinj : Function.Injective f := by
    intro x y hxy
    exact le_antisymm (le_of_not_gt (fun h ↦ (hlt y x).2 h |>.ne hxy.symm))
      (le_of_not_gt (fun h ↦ (hlt x y).2 h |>.ne hxy))
  have hsurj : Function.Surjective f := by
    intro y
    have hy : a ≤ pos y ∧ pos y < a + b := y.property
    have heq := Ordinal.add_sub_cancel_of_le hy.1
    have hcoord : pos y - a < b := by
      rw [← add_lt_add_iff_left a, heq]
      exact hy.2
    let x := Ordinal.enum (α := b.ToType) LT.lt ⟨pos y - a, by simpa using hcoord⟩
    have hxpos : bpos x = pos y - a := Ordinal.typein_enum LT.lt _
    refine ⟨x, Subtype.ext ((Ordinal.typein_inj LT.lt).mp ?_)⟩
    change pos (f x) = pos y
    rw [hpos, hxpos, heq]
  let e : b.ToType ≃o ordinalBlock V a b :=
    { Equiv.ofBijective f ⟨hinj, hsurj⟩ with
      map_rel_iff' := fun {x y} ↦ by
        change f x ≤ f y ↔ x ≤ y
        simpa only [not_lt] using (not_congr (hlt y x)) }
  rw [inheritedType, ← e.ordinalType_congr, Ordinal.type_toType]

/-- The natural-number position inside the canonical block of length `ω`. -/
noncomputable def omegaRemainder (a : Ordinal.{u}) : ℕ :=
  Classical.choose ((Ordinal.lt_omega0).mp (Ordinal.mod_lt a omega0_ne_zero))

private theorem omegaRemainder_spec (a : Ordinal.{u}) :
    (omegaRemainder a : Ordinal.{u}) = a % ω :=
  (Classical.choose_spec (Ordinal.lt_omega0.mp (Ordinal.mod_lt a omega0_ne_zero))).symm

private theorem omega_split_coord (a : Ordinal.{u}) :
    ω * (a / ω) + omegaRemainder a = a := by
  rw [omegaRemainder_spec, Ordinal.div_add_mod]

private theorem omega_div_of_coord (q : Ordinal.{u}) (n : ℕ) :
    (ω * q + (n : Ordinal)) / ω = q := by
  rw [Ordinal.mul_add_div q omega0_ne_zero, Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero]

private theorem omega_remainder_of_coord (q : Ordinal.{u}) (n : ℕ) :
    omegaRemainder (ω * q + (n : Ordinal)) = n := by
  have h := omega_split_coord (ω * q + (n : Ordinal))
  rw [omega_div_of_coord, add_right_inj] at h
  exact Nat.cast_injective h

/-- The residues of the natural-number positions give disjoint slices. -/
def omegaSlice (V : Type u) [LinearOrder V] [WellFoundedLT V]
    (M : ℕ) (i : Fin M) : Set V :=
  {v | omegaRemainder (Ordinal.typein (α := V) LT.lt v) % M = i.val}

theorem disjoint_omegaSlices {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    Disjoint (omegaSlice V M i) (omegaSlice V M j) := by
  apply Set.disjoint_left.mpr
  intro v hi hj
  exact hij (Fin.ext (hi.symm.trans hj))

private noncomputable def omegaShift {M : ℕ} (i : Fin M) (a : Ordinal.{u}) : Ordinal.{u} :=
  ω * (a / ω) + ((M * omegaRemainder a + i.val : ℕ) : Ordinal)

private theorem omegaShift_residue {M : ℕ} (i : Fin M) (a : Ordinal.{u}) :
    omegaRemainder (omegaShift i a) % M = i.val := by
  rw [omegaShift, omega_remainder_of_coord]
  simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

private theorem omegaShift_lt_of_quotient_lt {M : ℕ} (i : Fin M) {a b : Ordinal.{u}}
    (h : a / ω < b / ω) : omegaShift i a < ω * (b / ω) := by
  have hle := mul_le_mul_right (Order.succ_le_of_lt h) ω
  rw [Ordinal.mul_succ] at hle
  exact ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 _)).trans_le hle

private theorem omegaShift_strictMono {M : ℕ} (i : Fin M) :
    StrictMono (omegaShift.{u} i) := by
  intro a b hab
  have hq : a / ω ≤ b / ω := (Ordinal.mul_div_gc omega0_ne_zero).monotone_u hab.le
  rcases lt_or_eq_of_le hq with hlt | heq
  · exact (omegaShift_lt_of_quotient_lt i hlt).trans_le le_self_add
  · have hn : omegaRemainder a < omegaRemainder b := by
      have hleft := omega_split_coord a
      have hright := omega_split_coord b
      have h : ω * (a / ω) + (omegaRemainder a : Ordinal) <
          ω * (b / ω) + (omegaRemainder b : Ordinal) := by rwa [hleft, hright]
      rw [heq, add_lt_add_iff_left] at h
      exact_mod_cast h
    change ω * (a / ω) + _ < ω * (b / ω) + _
    rw [heq, add_lt_add_iff_left]
    exact_mod_cast Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn (Nat.zero_lt_of_lt i.isLt)) i.val

private theorem le_omegaShift {M : ℕ} (i : Fin M) (a : Ordinal.{u}) : a ≤ omegaShift i a := by
  have hM : 1 ≤ M := Nat.zero_lt_of_lt i.isLt
  have hn : omegaRemainder a ≤ M * omegaRemainder a + i.val := by
    calc
      omegaRemainder a = 1 * omegaRemainder a := (one_mul _).symm
      _ ≤ M * omegaRemainder a := Nat.mul_le_mul_right _ hM
      _ ≤ M * omegaRemainder a + i.val := Nat.le_add_right _ _
  nth_rw 1 [← omega_split_coord a]
  exact (add_le_add_iff_left _).2 (by exact_mod_cast hn)

/-- Each residue slice has full inherited type when the ambient type is
a limit ordinal. The embedding scales the position inside each `ω`-block. -/
theorem omegaSlice_full_type (M : ℕ) (i : Fin M) (hV : Order.IsSuccLimit (typeLT V)) :
    inheritedType (omegaSlice V M i) = typeLT V := by
  classical
  let τ := typeLT V
  let pos := Ordinal.typein (α := V) LT.lt
  obtain ⟨κ, hκ⟩ : ω ∣ τ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hV.isSuccPrelimit
  have hbound (v : V) : omegaShift i (pos v) < τ := by
    have hv := Ordinal.typein_lt_type LT.lt v
    have hq : pos v / ω < κ := (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).mp (hκ ▸ hv)
    have hedge := (mul_le_mul_right (Order.succ_le_of_lt hq) ω)
    rw [Ordinal.mul_succ, ← hκ] at hedge
    exact ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 _)).trans_le hedge
  let f (v : V) : omegaSlice V M i :=
    ⟨Ordinal.enum LT.lt ⟨omegaShift i (pos v), hbound v⟩, by
      change omegaRemainder (pos (Ordinal.enum LT.lt ⟨omegaShift i (pos v), hbound v⟩)) % M = i.val
      have heq : pos (Ordinal.enum LT.lt ⟨omegaShift i (pos v), hbound v⟩) = omegaShift i (pos v) :=
        Ordinal.typein_enum LT.lt _
      rw [heq]
      exact omegaShift_residue i _⟩
  have hf (v : V) : pos (f v).1 = omegaShift i (pos v) := Ordinal.typein_enum LT.lt _
  have hmono : StrictMono f := by
    intro v w hvw
    change (f v).1 < (f w).1
    apply (Ordinal.typein_lt_typein LT.lt).mp
    rw [hf, hf]
    exact omegaShift_strictMono i ((Ordinal.typein_lt_typein LT.lt).mpr hvw)
  apply le_antisymm
  · exact (OrderEmbedding.subtype (· ∈ omegaSlice V M i)).ltEmbedding.ordinal_type_le
  · exact (OrderEmbedding.ofStrictMono f hmono).ltEmbedding.ordinal_type_le

/-- Every residue slice retains an uncountable part of any uncountable
convex interval, even if the ambient order ends in a partial `ω`-block. -/
theorem uncountable_inter_omegaSlice {M : ℕ} (i : Fin M) (J : Set V)
    (hconvex : ∀ x ∈ J, ∀ z ∈ J, ∀ y, x ≤ y → y ≤ z → y ∈ J)
    (hJ : ¬ J.Countable) : ¬ (J ∩ omegaSlice V M i).Countable := by
  classical
  let pos := Ordinal.typein (α := V) LT.lt
  let q (v : V) := pos v / ω
  let live : Set V := {v ∈ J | ∃ w ∈ J, q v < q w}
  have hlast : (J \ live).Countable := by
    apply Set.countable_coe_iff.1
    apply Function.Injective.countable (f := fun v : ↥(J \ live) ↦ omegaRemainder (pos v.1))
    intro v w hrem
    have hq : q v.1 = q w.1 := by
      apply le_antisymm
      · exact le_of_not_gt (fun h ↦ w.property.2 ⟨w.property.1, v.1, v.property.1, h⟩)
      · exact le_of_not_gt (fun h ↦ v.property.2 ⟨v.property.1, w.1, w.property.1, h⟩)
    apply Subtype.ext
    apply (Ordinal.typein_inj LT.lt).mp
    exact (omega_split_coord (pos v.1)).symm.trans
      ((congrArg₂ (fun (q : Ordinal) (n : ℕ) ↦ ω * q + (n : Ordinal)) hq hrem).trans
        (omega_split_coord (pos w.1)))
  have hbound (v : live) : omegaShift i (pos v.1) < typeLT V := by
    obtain ⟨_, w, _, hw⟩ := v.property
    exact ((omegaShift_lt_of_quotient_lt i hw).trans_le
      (Ordinal.mul_div_le (pos w) ω)).trans (Ordinal.typein_lt_type LT.lt w)
  let f (v : live) : V := Ordinal.enum LT.lt ⟨omegaShift i (pos v.1), hbound v⟩
  have hf (v : live) : pos (f v) = omegaShift i (pos v.1) := Ordinal.typein_enum LT.lt _
  have himage (v : live) : f v ∈ J ∩ omegaSlice V M i := by
    obtain ⟨hv, w, hw, hqw⟩ := v.property
    have hle : v.1 ≤ f v := by
      apply le_of_not_gt
      intro hlt
      have ht := (Ordinal.typein_lt_typein LT.lt).2 hlt
      exact (not_lt_of_ge (le_omegaShift i (pos v.1))) (hf v ▸ ht)
    have hlt : f v < w := (Ordinal.typein_lt_typein LT.lt).1
      ((hf v).trans_lt ((omegaShift_lt_of_quotient_lt i hqw).trans_le (Ordinal.mul_div_le _ _)))
    exact ⟨hconvex _ hv w hw _ hle hlt.le, by
      change omegaRemainder (pos (f v)) % M = i.val
      rw [hf]
      exact omegaShift_residue i _⟩
  intro hc
  have : Countable ↥(J ∩ omegaSlice V M i) := hc.to_subtype
  have hlive : live.Countable := by
    apply Set.countable_coe_iff.1
    apply Function.Injective.countable (f := fun v : live ↦ (⟨f v, himage v⟩ : ↥(J ∩ omegaSlice V M i)))
    intro v w h
    apply Subtype.ext
    apply (Ordinal.typein_inj LT.lt).1
    apply (omegaShift_strictMono i).injective
    exact (hf v).symm.trans ((congrArg (fun x : ↥(J ∩ omegaSlice V M i) ↦ pos x.1) h).trans (hf w))
  apply hJ ((hlive.union hlast).mono ?_)
  intro v hv
  by_cases h : v ∈ live
  · exact Or.inl h
  · exact Or.inr ⟨hv, h⟩

/-- At a successor exponent the blocks starting at finite multiples of the
preceding power have that power as their inherited order type. -/
theorem successor_blocks (γ : Ordinal.{u}) (hV : typeLT V = ω ^ Order.succ γ) :
    ∃ B : ℕ → Set V,
      (∀ i, inheritedType (B i) = ω ^ γ) ∧
      ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y := by
  let B (n : ℕ) := ordinalBlock V (ω ^ γ * (n : Ordinal)) (ω ^ γ)
  refine ⟨B, ?_, ?_⟩
  · intro n
    apply ordinalBlock_type
    have h := (Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (n+1)) (Order.lt_succ γ)).le
    simpa only [hV, Nat.cast_add_one, mul_add, mul_one] using h
  · intro i j hij x hx y hy
    change ω ^ γ * (i : Ordinal) ≤ Ordinal.typein LT.lt x ∧
      Ordinal.typein LT.lt x < ω ^ γ * (i : Ordinal) + ω ^ γ at hx
    change ω ^ γ * (j : Ordinal) ≤ Ordinal.typein LT.lt y ∧
      Ordinal.typein LT.lt y < ω ^ γ * (j : Ordinal) + ω ^ γ at hy
    apply (Ordinal.typein_lt_typein LT.lt).mp
    refine hx.2.trans_le (?_ : ω ^ γ * (i : Ordinal) + ω ^ γ ≤ _)
    have hcast : ((i + 1 : ℕ) : Ordinal) ≤ (j : Ordinal) := by exact_mod_cast hij
    have hmul := (mul_le_mul_right hcast (ω ^ γ)).trans hy.1
    simpa only [Nat.cast_add_one, mul_add, mul_one] using hmul

/-- At a limit exponent, successful subblocks whose exponents are cofinal
already force the full parent order type. -/
theorem fullType_of_cofinal_powers {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ)
    {I : Type*} [LinearOrder I] (exponent : I → Ordinal.{u})
    (hmono : Monotone exponent) (hcofinal : ∀ η < γ, ∃ i, η ≤ exponent i)
    (A : Set V) (B : I → Set V) (hsub : ∀ i, B i ⊆ A)
    (hupper : inheritedType A ≤ ω ^ γ)
    (hhit : ∀ i, ∃ j, i ≤ j ∧ ω ^ exponent j ≤ inheritedType (B j)) :
    inheritedType A = ω ^ γ := by
  apply hupper.antisymm
  apply (opow_le_of_isSuccLimit omega0_ne_zero hγ).2
  intro η hη
  obtain ⟨i, hi⟩ := hcofinal η hη
  obtain ⟨j, hij, hj⟩ := hhit i
  exact (opow_le_opow_right omega0_pos (hi.trans (hmono hij))).trans
    (hj.trans (Ordinal.type_mono (hsub j)))

private theorem inheritedType_add_le {S T U : Set V} (hS : S ⊆ U) (hT : T ⊆ U)
    (hsep : ∀ x ∈ S, ∀ y ∈ T, x < y) :
    inheritedType S + inheritedType T ≤ inheritedType U := by
  rw [inheritedType, inheritedType, ← Ordinal.type_sum_lex]
  let f : S ⊕ T → U := Sum.elim (fun x ↦ ⟨x, hS x.property⟩)
    (fun y ↦ ⟨y, hT y.property⟩)
  apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
  intro a b hab
  cases hab with
  | inl h => exact h
  | inr h => exact h
  | sep x y => exact hsep x x.property y y.property

/-- At a successor exponent, cofinally many successful consecutive
subblocks give arbitrarily long ordinal sums of the preceding power. -/
theorem fullType_of_cofinal_successor_blocks (γ : Ordinal.{u}) (A : Set V)
    (B : ℕ → Set V) (hsub : ∀ i, B i ⊆ A)
    (hsep : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    (hupper : inheritedType A ≤ ω ^ Order.succ γ)
    (hhit : ∀ i, ∃ j, i ≤ j ∧ ω ^ γ ≤ inheritedType (B j)) :
    inheritedType A = ω ^ Order.succ γ := by
  let earlierBlocks (k : ℕ) : Set V := ⋃ j < k, B j
  have hprefix : ∀ n : ℕ, ∃ k, ω ^ γ * (n : Ordinal) ≤ inheritedType (earlierBlocks k) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨j, hj, hgood⟩ := hhit k
      refine ⟨j + 1, ?_⟩
      rw [Nat.cast_succ, mul_add, mul_one]
      apply (add_le_add hk hgood).trans
      apply inheritedType_add_le
      · intro x hx
        obtain ⟨i, hik, hxi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨i, hik.trans_le (hj.trans (Nat.le_succ j)), hxi⟩
      · exact fun _ hy ↦ mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j, hy⟩
      · intro x hx y hy
        obtain ⟨i, hik, hxi⟩ := mem_iUnion₂.mp hx
        exact hsep i j (hik.trans_le hj) x hxi y hy
  apply hupper.antisymm
  by_contra! hlower
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0_opow_succ.mp hlower
  obtain ⟨k, hk⟩ := hprefix n
  have hprefixSub : earlierBlocks k ⊆ A := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx
    exact hsub i hxi
  exact hn.not_ge (hk.trans (Ordinal.type_mono hprefixSub))

private theorem inheritedType_le_ambient (A : Set V) : inheritedType A ≤ typeLT V :=
  (OrderEmbedding.subtype (· ∈ A)).ltEmbedding.ordinal_type_le

private theorem inheritedType_inter_preimage (A B : Set V) :
    inheritedType ((Subtype.val : B → V) ⁻¹' A) = inheritedType (A ∩ B) := by
  let e : ↥((Subtype.val : B → V) ⁻¹' A) ≃o ↥(A ∩ B) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr

/-- A set whose inherited order type is a power of `ω` cannot be covered
by two subsets both having smaller inherited order type. -/
theorem omega_power_binary_cover (γ : Ordinal.{u}) :
    ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], typeLT W = ω ^ γ →
      ∀ A B : Set W, A ∪ B = Set.univ → inheritedType A = ω ^ γ ∨ inheritedType B = ω ^ γ := by
  classical
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro W _ _ hW A B hcover
    have hWpos : typeLT W ≠ 0 := by simp [hW]
    have hWne : Nonempty W := Ordinal.type_ne_zero_iff_nonempty.mp hWpos
    obtain ⟨w⟩ := hWne
    have hmem : w ∈ A ∪ B := hcover ▸ mem_univ w
    have hsize (S : Set W) (hw : w ∈ S) : inheritedType S = ω ^ (0 : Ordinal.{u}) := by
      have hne : inheritedType S ≠ 0 := Ordinal.type_ne_zero_iff_nonempty.mpr ⟨⟨w, hw⟩⟩
      exact ((inheritedType_le_ambient S).trans hW.le).antisymm
        (by simpa using Order.one_le_iff_ne_zero.mpr hne)
    exact hmem.elim (fun h ↦ Or.inl (hsize A h)) (fun h ↦ Or.inr (hsize B h))
  | add_one γ ih =>
    intro W _ _ hW A B hcover
    rw [← Order.succ_eq_add_one] at hW ⊢
    obtain ⟨C, hC, hsep⟩ := successor_blocks γ hW
    have hlocal (i : ℕ) : inheritedType (A ∩ C i) = ω ^ γ ∨ inheritedType (B ∩ C i) = ω ^ γ := by
      have hcov : (Subtype.val : C i → W) ⁻¹' A ∪ Subtype.val ⁻¹' B = Set.univ := by
        rw [← preimage_union, hcover, preimage_univ]
      have h := ih (C i) (hC i) _ _ hcov
      simpa only [inheritedType_inter_preimage] using h
    have hfinish (S : Set W) (hhit : ∀ i, ∃ j, i ≤ j ∧ inheritedType (S ∩ C j) = ω ^ γ) :
        inheritedType S = ω ^ Order.succ γ := by
      apply fullType_of_cofinal_successor_blocks γ S (fun j ↦ S ∩ C j) (fun _ ↦ inter_subset_left)
      · exact fun i j hij x hx y hy ↦ hsep i j hij x hx.2 y hy.2
      · exact (inheritedType_le_ambient S).trans hW.le
      · intro i
        obtain ⟨j, hij, hj⟩ := hhit i
        exact ⟨j, hij, hj.ge⟩
    by_cases hA : ∀ i, ∃ j, i ≤ j ∧ inheritedType (A ∩ C j) = ω ^ γ
    · exact Or.inl (hfinish A hA)
    · push Not at hA
      obtain ⟨k, hk⟩ := hA
      apply Or.inr (hfinish B ?_)
      intro n
      exact ⟨max k n, le_max_right _ _, (hlocal _).resolve_left (hk _ (le_max_left _ _))⟩
  | limit γ hγ ih =>
    intro W _ _ hW A B hcover
    by_contra! hbad
    have hA : inheritedType A < ω ^ γ := lt_of_le_of_ne
      ((inheritedType_le_ambient A).trans hW.le) hbad.1
    have hB : inheritedType B < ω ^ γ := lt_of_le_of_ne
      ((inheritedType_le_ambient B).trans hW.le) hbad.2
    obtain ⟨η, hη, hlt⟩ := (Ordinal.lt_opow_of_isSuccLimit omega0_ne_zero hγ).mp (max_lt hA hB)
    let C := ordinalBlock W 0 (ω ^ η)
    have hC : inheritedType C = ω ^ η := ordinalBlock_type _ _ (by
      rw [zero_add, hW]
      exact opow_le_opow_right omega0_pos hη.le)
    have hcov : (Subtype.val : C → W) ⁻¹' A ∪ Subtype.val ⁻¹' B = Set.univ := by
      rw [← preimage_union, hcover, preimage_univ]
    have h := ih η hη C hC _ _ hcov
    rw [inheritedType_inter_preimage, inheritedType_inter_preimage] at h
    rcases h with h | h
    · exact (lt_of_le_of_lt (le_max_left _ _) hlt).not_ge
        (h ▸ Ordinal.type_mono (t := A) (inter_subset_left : A ∩ C ⊆ A))
    · exact (lt_of_le_of_lt (le_max_right _ _) hlt).not_ge
        (h ▸ Ordinal.type_mono (t := B) (inter_subset_left : B ∩ C ⊆ B))

/-- Binary partition of a full-type subset, in its inherited order. -/
theorem omega_power_union (γ : Ordinal.{u}) (A B : Set V)
    (h : inheritedType (A ∪ B) = ω ^ γ) :
    inheritedType A = ω ^ γ ∨ inheritedType B = ω ^ γ := by
  let C := A ∪ B
  have hcov : (Subtype.val : C → V) ⁻¹' A ∪ Subtype.val ⁻¹' B = Set.univ := by
    rw [← preimage_union]
    exact Set.eq_univ_of_forall (fun x ↦ x.property)
  have hparts := omega_power_binary_cover γ C h _ _ hcov
  rw [inheritedType_inter_preimage, inheritedType_inter_preimage] at hparts
  simpa only [C, inter_eq_left.mpr subset_union_left, inter_eq_left.mpr subset_union_right] using hparts

/-- In a finite cover of a set by sets of smaller order type, the type
of the union cannot be a power of `ω`. -/
theorem omega_power_finite_cover {I : Type*} (γ : Ordinal.{u}) (F : Finset I) (A : I → Set V)
    (h : inheritedType (⋃ i ∈ F, A i) = ω ^ γ) :
    ∃ i ∈ F, inheritedType (A i) = ω ^ γ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hzero : inheritedType (∅ : Set V) = 0 := Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance
    simp [hzero] at h
    exact False.elim (opow_ne_zero γ omega0_ne_zero h.symm)
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases omega_power_union γ _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨i, hi, hgood⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hgood⟩

end OrdinalBlocks

#print axioms essential_tail_union
#print axioms aggregate_certificates
#print axioms depth_selection_antichain
#print axioms uncountable_survivors_of_disjoint_slices
#print axioms measure_avoiding_dyadic_failures
#print axioms fairCantor_unique_extension_bound
#print axioms cantor_positive_certificate_has_point
#print axioms aleph0_lt_fairCantorCovNull
#print axioms cantor_positive_set_avoids_small_null_family
#print axioms wellFounded_null_certificates
#print axioms NullCertificate.exists_good
#print axioms fullType_of_cofinal_powers
#print axioms fullType_of_cofinal_successor_blocks
#print axioms omega_power_binary_cover
#print axioms omega_power_finite_cover
#print axioms omegaSlice_full_type
#print axioms uncountable_inter_omegaSlice

end Erdos601
