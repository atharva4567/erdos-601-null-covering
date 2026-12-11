import Erdos601ReverseProduct
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Instances.Nat

/-! Category and the ray partition relation on the reverse product. -/

namespace Erdos601.Category

open Set Adaptive ReverseProduct
open scoped Topology

noncomputable section

/-- The Baire space formulation of \(\operatorname{cov}(\mathcal M)>\aleph_1\). -/
def CategoryAvoidance : Prop :=
  ∀ M : Index → Set (ℕ → ℕ), (∀ i, IsMeagre (M i)) → (⋃ i, M i) ≠ univ

private def hitsAfter (D : Set ℕ) (h : ℕ → ℕ) (m : ℕ) : Set (ℕ → ℕ) :=
  {g | D.Infinite → ∃ a ∈ D, m < a ∧ g a = h a}

private theorem hitsAfter_open_dense (D : Set ℕ) (h : ℕ → ℕ) (m : ℕ) :
    IsOpen (hitsAfter D h m) ∧ Dense (hitsAfter D h m) := by
  classical
  by_cases infinite : D.Infinite
  · constructor
    · have eq : hitsAfter D h m =
          ⋃ a : {a : ℕ // a ∈ D ∧ m < a}, {g : ℕ → ℕ | g a = h a} := by
        ext g
        constructor
        · intro hg
          obtain ⟨a, ha, gt, val⟩ := hg infinite
          exact mem_iUnion.mpr ⟨⟨a, ha, gt⟩, val⟩
        · intro hg _
          obtain ⟨a, ha⟩ := mem_iUnion.mp hg
          exact ⟨a, a.property.1, a.property.2, ha⟩
      rw [eq]
      apply isOpen_iUnion
      intro a
      change IsOpen ((fun g : ℕ → ℕ ↦ g a.val) ⁻¹' {h a.val})
      exact (isOpen_discrete _).preimage (continuous_apply a.val)
    · apply dense_iff_inter_open.mpr
      rintro U openU ⟨g, hg⟩
      obtain ⟨F, s, within, subsetU⟩ := isOpen_pi_iff.mp openU g hg
      obtain ⟨a, ha⟩ := (infinite.sdiff (F.finite_toSet.union (finite_Iic m))).nonempty
      have notF : a ∉ F := fun hF ↦ ha.2 (Or.inl hF)
      have gt : m < a := lt_of_not_ge fun hle ↦ ha.2 (Or.inr hle)
      refine ⟨Function.update g a (h a), subsetU ?_, ?_⟩
      · intro b hb
        have ne : b ≠ a := fun eq ↦ notF (eq ▸ hb)
        rw [Function.update_of_ne ne]
        exact (within b hb).2
      · intro _
        exact ⟨a, ha.1, gt, Function.update_self a (h a) g⟩
  · have eq : hitsAfter D h m = univ := by
      ext g
      exact ⟨fun _ ↦ trivial, fun _ hinf ↦ (infinite hinf).elim⟩
    rw [eq]
    exact ⟨isOpen_univ, dense_univ⟩

/-- One function agrees infinitely often with every indexed partial function
whose domain is infinite. Values of the total extensions off their domains
play no role. -/
theorem infinite_agreement (avoid : CategoryAvoidance)
    (D : Index → Set ℕ) (h : Index → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, (D i).Infinite → {a | a ∈ D i ∧ g a = h i a}.Infinite := by
  let M (i : Index) := ⋃ m : ℕ, (hitsAfter (D i) (h i) m)ᶜ
  have meager : ∀ i, IsMeagre (M i) := by
    intro i
    apply isMeagre_iUnion
    intro m
    have dense := hitsAfter_open_dense (D i) (h i) m
    exact (isClosed_isNowhereDense_iff_compl.mpr (by simpa only [compl_compl] using dense)).2.isMeagre
  obtain ⟨g, good⟩ := (ne_univ_iff_exists_notMem _).mp (avoid M meager)
  refine ⟨g, fun i inf ↦ infinite_iff_exists_gt.mpr (fun m ↦ ?_)⟩
  have hit : g ∈ hitsAfter (D i) (h i) m := by
    by_contra failure
    exact good (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨m, failure⟩⟩)
  obtain ⟨a, ha, gt, agree⟩ := hit inf
  exact ⟨a, ⟨ha, agree⟩, gt⟩

private def slice (A : Set Columns) (i : Index) : Set ℕ :=
  {n | (i, n) ∈ A}

private def infiniteColumns (A : Set Columns) : Set Index :=
  {i | (slice A i).Infinite}

private theorem column_antichain (G : SimpleGraph Columns) (rayless : Rayless G)
    (A : Set Columns) (i : Index) (large : (slice A i).Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ n ∈ B, (i,n) ∈ A) ∧
      GraphIndependent G ((fun n : ℕ ↦ (i,n)) '' B) := by
  let e (n : ℕ) := (i,n)
  have inj : Function.Injective e := fun _ _ eq ↦ congrArg Prod.snd eq
  obtain ⟨C, sub, inf, independent⟩ := infinite_independent_subset rayless
    (e '' slice A i) (large.image inj.injOn)
  have eq : e '' (e ⁻¹' C) = C := by
    apply image_preimage_eq_of_subset
    exact sub.trans (image_subset_range _ _)
  refine ⟨e ⁻¹' C, ?_, ?_, eq.symm ▸ independent⟩
  · intro finite
    exact inf (eq ▸ finite.image e)
  · intro n hn
    obtain ⟨m, hm, same⟩ := sub hn
    exact inj same ▸ hm

private theorem separate_labels {L : Type} (G : SimpleGraph Columns) (rayless : Rayless G)
    (W : Set Columns) (label : Columns → L)
    (sameLabel : ∀ ⦃v w⦄, v ∈ W → w ∈ W → G.Adj v w → label v = label w)
    (avoids : ∀ K : Set L, K.Countable → StronglyCofinal (W \ label ⁻¹' K)) :
    ∃ A, GraphIndependent G A ∧ StronglyCofinal A := by
  let vertices (a : Index × Set ℕ) : Set Columns := (fun n ↦ (a.1,n)) '' a.2
  let columnsUpTo (i : Index) := Iic i
  have countableColumnsUpTo (i : Index) : (columnsUpTo i).Countable :=
    ((past_countable i).insert i).mono (fun j hj ↦ by
      change j ≤ i at hj
      rcases lt_or_eq_of_le hj with lt | rfl
      · exact mem_insert_of_mem _ lt
      · exact mem_insert _ _)
  have next (i : Index) (previous : ∀ j < i, Index × Set ℕ) :
      ∃ a : Index × Set ℕ,
        (a.2.Infinite ∧ vertices a ⊆ W ∧ GraphIndependent G (vertices a)) ∧
        ∀ j (lt : j < i), (previous j lt).1 < a.1 ∧
            Disjoint (label '' vertices a) (label '' vertices (previous j lt)) := by
    let _ : Countable (Iio i) := (past_countable i).to_subtype
    let old (j : Iio i) := previous j.val j.property
    let K := ⋃ j : Iio i, label '' vertices (old j)
    have smallK : K.Countable := countable_iUnion fun j ↦
      ((to_countable (old j).2).image _).image _
    let forbidden := ⋃ j : Iio i, columnsUpTo (old j).1
    have smallForbidden : forbidden.Countable := countable_iUnion fun j ↦ countableColumnsUpTo _
    obtain ⟨c, good, fresh⟩ := not_subset.mp (show
        ¬ infiniteColumns (W \ label ⁻¹' K) ⊆ forbidden from
      fun sub ↦ avoids K smallK (smallForbidden.mono sub))
    obtain ⟨B, inf, allowed, independent⟩ := column_antichain G rayless _ c good
    refine ⟨(c,B), ⟨inf, ?_, independent⟩, ?_⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact (allowed n hn).1
    · intro j hj
      refine ⟨lt_of_not_ge (fun le ↦ fresh (mem_iUnion.mpr ⟨⟨j,hj⟩,le⟩)), ?_⟩
      apply disjoint_left.mpr
      rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩ prior
      exact (allowed n hn).2 (mem_iUnion.mpr ⟨⟨j,hj⟩,prior⟩)
  let chooseSlice : Index → Index × Set ℕ := wellFounded_lt.fix fun i previous ↦
    (next i previous).choose
  have chosen (i : Index) :
      ((chooseSlice i).2.Infinite ∧ vertices (chooseSlice i) ⊆ W ∧
        GraphIndependent G (vertices (chooseSlice i))) ∧
      ∀ j < i, (chooseSlice j).1 < (chooseSlice i).1 ∧
        Disjoint (label '' vertices (chooseSlice i)) (label '' vertices (chooseSlice j)) := by
    have eq : chooseSlice i = (next i (fun j _ ↦ chooseSlice j)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (next i (fun j _ ↦ chooseSlice j)).choose_spec
  let A := ⋃ i, vertices (chooseSlice i)
  refine ⟨A, ?_, ?_⟩
  · intro v w hv hw adj
    obtain ⟨i, vi⟩ := mem_iUnion.mp hv
    obtain ⟨j, wj⟩ := mem_iUnion.mp hw
    have eq := sameLabel ((chosen i).1.2.1 vi) ((chosen j).1.2.1 wj) adj
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact disjoint_left.mp ((chosen j).2 i lt).2 ⟨w,wj,rfl⟩ ⟨v,vi,eq⟩
    · exact (chosen i).1.2.2 vi wj adj
    · exact disjoint_left.mp ((chosen i).2 j gt).2 ⟨v,vi,rfl⟩ ⟨w,wj,eq.symm⟩
  · intro small
    have mono : StrictMono (fun i ↦ (chooseSlice i).1) := fun _ j lt ↦ ((chosen j).2 _ lt).1
    apply index_uncountable
    apply (small.preimage mono.injective).mono
    intro i _
    apply (chosen i).1.1.mono
    intro n hn
    exact mem_iUnion.mpr ⟨i, ⟨n,hn,rfl⟩⟩

private theorem choose_depths {L : Type} (G : SimpleGraph Columns) (W : Set Columns)
    (label : Columns → L) (depth : Columns → ℕ)
    (sameLabel : ∀ ⦃v w⦄, v ∈ W → w ∈ W → G.Adj v w → label v = label w)
    (differentDepth : ∀ ⦃v w⦄, G.Adj v w → depth v ≠ depth w)
    (avoid : CategoryAvoidance) (K : Set L) (countableK : K.Countable)
    (many : StronglyCofinal (W ∩ label ⁻¹' K))
    (small : ∀ l, ¬ StronglyCofinal (W ∩ label ⁻¹' {l})) :
    ∃ A, GraphIndependent G A ∧ StronglyCofinal A := by
  classical
  obtain ⟨code, injective⟩ := Set.countable_iff_exists_injective.mp countableK
  let used (i : Index) : Set K := {k | ∃ n, (i,n) ∈ W ∧ label (i,n) = k.val}
  let D (i : Index) : Set ℕ := code '' used i
  have represent (i : Index) (z : D i) :
      ∃ n, ∃ (_ : (i,n) ∈ W) (hk : label (i,n) ∈ K), code ⟨label (i,n),hk⟩ = z.val := by
    obtain ⟨k, ⟨n, hn, same⟩, eq⟩ := z.property
    have member : label (i,n) ∈ K := same ▸ k.property
    exact ⟨n, hn, member, (congrArg code (Subtype.ext same)).trans eq⟩
  choose representative spec using represent
  let h (i : Index) (a : ℕ) : ℕ :=
    if ha : a ∈ D i then depth (i, representative i ⟨a,ha⟩) else 0
  obtain ⟨g, agrees⟩ := infinite_agreement avoid D h
  let bad := ⋃ k : K, infiniteColumns (W ∩ label ⁻¹' {k.val})
  let _ : Countable K := countableK.to_subtype
  have badCount : bad.Countable := countable_iUnion (fun k : K ↦
    not_not.mp (show ¬ ¬ (infiniteColumns (W ∩ label ⁻¹' {k.val})).Countable from small k.val))
  let good := infiniteColumns (W ∩ label ⁻¹' K) \ bad
  have manyGood : ¬ good.Countable := by
    intro finite
    apply many
    exact (finite.union badCount).mono (fun i hi ↦ by
      by_cases b : i ∈ bad
      · exact Or.inr b
      · exact Or.inl ⟨hi,b⟩)
  have infiniteCode (i : Index) (hi : i ∈ good) : (D i).Infinite := by
    intro finite
    have finiteLabels : (used i).Finite := finite.of_finite_image injective.injOn
    have unionSmall : (⋃ k ∈ used i, slice (W ∩ label ⁻¹' {k.val}) i).Finite := by
      apply finiteLabels.biUnion
      intro k _
      apply not_infinite.mp
      intro large
      exact hi.2 (mem_iUnion.mpr ⟨k,large⟩)
    have inf : (slice (W ∩ label ⁻¹' K) i).Infinite := hi.1
    apply inf
    apply unionSmall.subset
    intro n hn
    exact mem_iUnion₂.mpr ⟨⟨label (i,n), hn.2⟩, ⟨n, hn.1, rfl⟩, ⟨hn.1,rfl⟩⟩
  let A : Set Columns := {v ∈ W | ∃ hk : label v ∈ K, g (code ⟨label v,hk⟩) = depth v}
  refine ⟨A, ?_, ?_⟩
  · rintro v w ⟨hv,kv,gv⟩ ⟨hw,kw,gw⟩ edge
    have eq : (⟨label v,kv⟩ : K) = ⟨label w,kw⟩ := Subtype.ext (sameLabel hv hw edge)
    exact differentDepth edge (gv.symm.trans ((congrArg (g ∘ code) eq).trans gw))
  · intro few
    apply manyGood
    apply few.mono
    intro i hi
    let M : Set ℕ := {z | z ∈ D i ∧ g z = h i z}
    have MInf : M.Infinite := agrees i (infiniteCode i hi)
    let _ : Infinite M := infinite_coe_iff.mpr MInf
    let f (z : M) := representative i ⟨z.val,z.property.1⟩
    have fSpec (z : M) :
        (i,f z) ∈ W ∧ ∃ hk : label (i,f z) ∈ K, code ⟨label (i,f z),hk⟩ = z.val := by
      obtain ⟨hW,hK,eq⟩ := spec i ⟨z.val,z.property.1⟩
      exact ⟨hW,hK,eq⟩
    have fInj : Function.Injective f := by
      intro z w eq
      obtain ⟨_, hz, ez⟩ := fSpec z
      obtain ⟨_, hw, ew⟩ := fSpec w
      apply Subtype.ext
      rw [← ez, ← ew]
      exact congrArg code (Subtype.ext (congrArg (fun n ↦ label (i,n)) eq))
    apply (infinite_range_of_injective fInj).mono
    rintro _ ⟨z,rfl⟩
    obtain ⟨hw,hk,eq⟩ := fSpec z
    refine ⟨hw,hk, ?_⟩
    rw [eq]
    have val := z.property.2
    change g z.val = h i z.val at val
    simpa only [h, dif_pos z.property.1, f] using val

private theorem labeled_category {L : Type} (G : SimpleGraph Columns) (rayless : Rayless G)
    (W : Set Columns) (label : Columns → L) (depth : Columns → ℕ)
    (sameLabel : ∀ ⦃v w⦄, v ∈ W → w ∈ W → G.Adj v w → label v = label w)
    (differentDepth : ∀ ⦃v w⦄, G.Adj v w → depth v ≠ depth w)
    (large : StronglyCofinal W) (small : ∀ l, ¬ StronglyCofinal (W ∩ label ⁻¹' {l}))
    (avoid : CategoryAvoidance) : ∃ A, GraphIndependent G A ∧ StronglyCofinal A := by
  classical
  by_cases canSeparate : ∀ K : Set L, K.Countable → StronglyCofinal (W \ label ⁻¹' K)
  · exact separate_labels G rayless W label sameLabel canSeparate
  · push Not at canSeparate
    obtain ⟨K,countK,smallOut⟩ := canSeparate
    have fewOut : (infiniteColumns (W \ label ⁻¹' K)).Countable := not_not.mp smallOut
    apply choose_depths G W label depth sameLabel differentDepth avoid K countK _ small
    intro smallIn
    apply large
    apply (smallIn.union fewOut).mono
    intro i hi
    have eq : slice W i = slice (W ∩ label ⁻¹' K) i ∪ slice (W \ label ⁻¹' K) i := by
      ext n
      change (i,n) ∈ W ↔ ((i,n) ∈ W ∧ label (i,n) ∈ K) ∨
        ((i,n) ∈ W ∧ ¬ label (i,n) ∈ K)
      by_cases mem : label (i,n) ∈ K <;> simp [mem]
    change (slice W i).Infinite at hi
    rw [eq] at hi
    exact infinite_union.mp hi

private theorem stronglyCofinal_mono {A B : Set Columns} (sub : A ⊆ B)
    (large : StronglyCofinal A) : StronglyCofinal B := by
  intro count
  apply large
  apply count.mono
  intro i good
  change (slice A i).Infinite at good
  exact good.mono fun _ member ↦ sub member

private theorem prefix_path {G : SimpleGraph Columns} {T : Set (List Columns)}
    (forest : PathForest G T) (p : Columns → List Columns)
    (ends : ∀ v, p v ∈ T ∧ (p v).getLast? = some v)
    (v : Columns) (k : ℕ) (pos : 0 < k) (len : k ≤ (p v).length) :
    ∃ w, p w = (p v).take k := by
  let t := (p v).take k
  have hlen : t.length = k := by simp [t, Nat.min_eq_left len]
  have nonempty : t ≠ [] := List.ne_nil_of_length_pos (hlen ▸ pos)
  have member : t ∈ T := forest.prefix_mem (ends v).1 nonempty (List.take_prefix _ _)
  cases h : t.getLast? with
  | none => exact (nonempty (List.getLast?_eq_none_iff.mp h)).elim
  | some w => exact ⟨w, forest.unique_end (ends w).1 member ((ends w).2.trans h.symm)⟩

open VertexCover (cone)

private theorem prefix_category {G : SimpleGraph Columns} (rayless : Rayless G)
    {T : Set (List Columns)} (forest : PathForest G T) (p : Columns → List Columns)
    (ends : ∀ v, p v ∈ T ∧ (p v).getLast? = some v)
    (sub : G ≤ pathComparability p) (injective : Function.Injective p)
    (W : Set Columns) (large : StronglyCofinal W) (k : ℕ) (pos : 0 < k)
    (lengthEnough : ∀ v ∈ W, k ≤ (p v).length)
    (smallPrefix : ∀ v ∈ W, ∀ c, p c = (p v).take k → ¬ StronglyCofinal (cone p c))
    (avoid : CategoryAvoidance) : ∃ A, GraphIndependent G A ∧ StronglyCofinal A := by
  let label (v : Columns) := (p v).take k
  have takeEqual : ∀ ⦃v w⦄, v ∈ W → PathAncestor p v w → label v = label w := by
    intro v w member edge
    change (p v).take k = (p w).take k
    rw [List.prefix_iff_eq_take.mp edge.1, List.take_take, Nat.min_eq_left (lengthEnough _ member)]
  apply labeled_category G rayless W label (fun v ↦ (p v).length) _ _ large _ avoid
  · intro v w hv hw edge
    exact (sub edge).elim (takeEqual hv) (fun backwards ↦ (takeEqual hw backwards).symm)
  · intro v w edge
    exact (sub edge).elim (fun h ↦ (h.length_lt injective).ne) (fun h ↦ (h.length_lt injective).ne.symm)
  · intro t full
    have present : (infiniteColumns (W ∩ label ⁻¹' {t})).Nonempty :=
      nonempty_iff_ne_empty.mpr fun eq ↦ full (show
        (infiniteColumns (W ∩ label ⁻¹' {t})).Countable from eq.symm ▸ countable_empty)
    obtain ⟨i, hi⟩ := present
    obtain ⟨n, hn⟩ := (show (slice (W ∩ label ⁻¹' {t}) i).Infinite from hi).nonempty
    obtain ⟨c, hc⟩ := prefix_path forest p ends (i,n) k pos (lengthEnough _ hn.1)
    have pc : p c = t := hc.trans (mem_singleton_iff.mp hn.2)
    apply smallPrefix (i,n) hn.1 c hc
    apply stronglyCofinal_mono _ full
    intro v hv
    change p c <+: p v
    have same : label v = t := mem_singleton_iff.mp hv.2
    rw [pc, ← same]
    exact List.take_prefix _ _

/-- Category avoidance implies the ray partition relation for all graphs on
the reverse product. The forest normalization is part of the proof. -/
theorem positive_of_categoryAvoidance (avoid : CategoryAvoidance) : ReverseProduct.Positive := by
  classical
  intro G rayless
  obtain ⟨T,p,forest,ends,sub,forestRayless⟩ := exists_normal_rayless_comparability rayless
  have inj : Function.Injective p := by
    intro v w same
    exact Option.some.inj ((ends v).2.symm.trans (same ▸ (ends w).2))
  by_cases any : ∃ c, StronglyCofinal (cone p c)
  · obtain ⟨c, large, lowest⟩ := (descent_wf p inj forestRayless).has_min
      {v | StronglyCofinal (cone p v)} any
    let W := cone p c \ {c}
    have WLarge : StronglyCofinal W := by
      intro small
      apply large
      apply small.mono
      intro i hi
      apply ((show (slice (cone p c) i).Infinite from hi).sdiff (finite_singleton c.2)).mono
      intro n hn
      exact ⟨hn.1, fun he ↦ hn.2 (mem_singleton_iff.mpr
        (congrArg Prod.snd (mem_singleton_iff.mp he)))⟩
    have lengthEnough (v : Columns) (hv : v ∈ W) : (p c).length + 1 ≤ (p v).length :=
      (show PathAncestor p c v from ⟨hv.1, (fun eq ↦ hv.2 (mem_singleton_iff.mpr eq.symm))⟩).length_lt inj
    apply prefix_category rayless forest p ends sub inj W WLarge ((p c).length + 1)
      (Nat.succ_pos _) lengthEnough _ avoid
    intro v hv w pathW wFull
    apply lowest w wFull
    refine ⟨?_, ?_⟩
    · rw [pathW]
      have hpre : p c <+: p v := hv.1
      calc
        p c = (p v).take (p c).length := List.prefix_iff_eq_take.mp hpre
        _ <+: (p v).take ((p c).length + 1) := List.take_prefix_take_left (Nat.le_succ _)
    · intro same
      subst w
      have eq := congrArg List.length pathW
      rw [List.length_take, Nat.min_eq_left (lengthEnough v hv)] at eq
      exact Nat.succ_ne_self _ eq.symm
  · have full : StronglyCofinal (univ : Set Columns) := by
      intro count
      exact index_uncountable (count.mono (fun _ _ ↦ infinite_univ.mono (fun _ _ ↦ trivial)))
    apply prefix_category rayless forest p ends sub inj univ full 1 Nat.zero_lt_one _ _ avoid
    · intro v _
      exact List.length_pos_iff.mpr (forest.nonempty_path (ends v).1)
    · intro _ _ c _ large
      exact any ⟨c,large⟩

theorem ordered_positive_of_categoryAvoidance (avoid : CategoryAvoidance) :
    ReverseProduct.OrderedPositive :=
  positive_iff_orderedPositive.mp (positive_of_categoryAvoidance avoid)

#print axioms infinite_agreement
#print axioms positive_of_categoryAvoidance
#print axioms ordered_positive_of_categoryAvoidance

end

end Erdos601.Category
