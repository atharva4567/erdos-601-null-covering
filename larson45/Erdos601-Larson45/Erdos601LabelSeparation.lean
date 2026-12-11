import Erdos601DescendantRank

/-! Simultaneous label separation for finite-power row requests. -/
namespace Erdos601.LabelSeparation

open Set Ordinal CohenRows Adaptive Patterns
open scoped Cardinal Ordinal

noncomputable section

variable {V L : Type} [LinearOrder V]

private def fiber (label : V → L) (l : L) : Set V := {x | label x = l}

private def pairIndex : Index × Index ↪ Index := by
  apply ((Cardinal.le_def _ _).mp ?_).some
  rw [Cardinal.mk_prod, Cardinal.lift_id]
  simp only [Index, Cardinal.mk_toType, Ordinal.card_omega]
  exact (Cardinal.mul_eq_self Cardinal.aleph0_lt_aleph_one.le).le

private theorem power_empty (n : ℕ) : ¬ Power Index n (∅ : Set V) := by
  induction n with
  | zero => simp [Power]
  | succ n ih =>
    rintro ⟨U, large, blocks, good, _⟩
    have present : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun eq ↦ large (eq.symm ▸ countable_empty))
    obtain ⟨i, hi⟩ := present
    have empty : blocks i = ∅ := subset_empty_iff.mp (good i hi).1
    exact ih (empty ▸ (good i hi).2)

/-- A request is resolved by choosing uncountably many options at each
of its terminal jobs. Each option lies inside one label class. -/
structure Plan (label : V → L) (A : Set V) (goal : Set V → Prop) where
  Job : Type
  code : Job ↪ Index
  good : Job → Set Index
  block : Job → Index → Set V
  tag : Job → Index → L
  large : ∀ j, ¬ (good j).Countable
  contained : ∀ j i, i ∈ good j → block j i ⊆ A ∩ fiber label (tag j i)
  rare : ∀ j l, {i ∈ good j | tag j i = l}.Countable
  assemble : ∀ B : Job → Set Index,
    (∀ j, B j ⊆ good j) → (∀ j, ¬ (B j).Countable) → goal (⋃ j, ⋃ i ∈ B j, block j i)

private theorem plan_from_hit (label : V → L) (A : Set V) (cells : Index → Set V)
    (n : ℕ) (goal : Set V → Prop) (large : Hit cells n A)
    (proper : ∀ l, ¬ Hit cells n (A ∩ fiber label l))
    (promote : ∀ B, Hit cells n B → goal B)
    (next : ∀ W, Power Index n W → (∀ l, ¬ Power Index n (W ∩ fiber label l)) →
      Nonempty (Plan label W (Power Index n))) : Nonempty (Plan label A goal) := by
  classical
  let marked : Set Index := {i | ∃ l, Power Index n ((A ∩ cells i) ∩ fiber label l)}
  by_cases few : marked.Countable
  · let U := {i | Power Index n (A ∩ cells i)} \ marked
    have many : ¬ U.Countable := by
      intro small
      exact large ((small.union few).mono (fun i hi ↦ by
        by_cases hm : i ∈ marked
        · exact Or.inr hm
        · exact Or.inl ⟨hi, hm⟩))
    let child (i : U) := (next (A ∩ cells i.val) i.property.1
      (fun l many ↦ i.property.2 ⟨l, many⟩)).some
    let J := Σ i : U, (child i).Job
    let encode : J ↪ Index := ⟨fun z ↦ pairIndex (z.1.val, (child z.1).code z.2), by
      rintro ⟨i, j⟩ ⟨k, l⟩ he
      have eq := pairIndex.injective he
      have ik : i = k := Subtype.ext (congrArg Prod.fst eq)
      subst k
      exact congrArg (Sigma.mk i) ((child i).code.injective (congrArg Prod.snd eq))⟩
    refine ⟨⟨J, encode, fun z ↦ (child z.1).good z.2, fun z ↦ (child z.1).block z.2,
      fun z ↦ (child z.1).tag z.2, fun z ↦ (child z.1).large z.2, ?_,
      fun z ↦ (child z.1).rare z.2, ?_⟩⟩
    · intro z i h x hx
      have sub := (child z.1).contained z.2 i h hx
      exact ⟨sub.1.1, sub.2⟩
    · intro B allowed big
      apply promote
      intro small
      apply many
      apply small.mono
      intro i hi
      let j : U := ⟨i, hi⟩
      have goodChild := (child j).assemble (fun k ↦ B ⟨j,k⟩)
        (fun k ↦ allowed ⟨j,k⟩) (fun k ↦ big ⟨j,k⟩)
      apply power_mono _ goodChild
      intro x hx
      obtain ⟨k, hx⟩ := mem_iUnion.mp hx
      obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨mem_iUnion.mpr ⟨⟨j,k⟩, mem_iUnion₂.mpr ⟨a,ha,hx⟩⟩,
        ((child j).contained k a (allowed ⟨j,k⟩ ha) hx).1.2⟩
  · have nonempty : marked.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (fun eq ↦ few (eq.symm ▸ countable_empty))
    let default := nonempty.choose_spec.choose
    let tag (i : Index) : L := if h : i ∈ marked then h.choose else default
    have tagWorks (i : Index) (h : i ∈ marked) : Power Index n ((A ∩ cells i) ∩ fiber label (tag i)) := by
      simp only [tag, dif_pos h]
      exact h.choose_spec
    let block (i : Index) := (A ∩ cells i) ∩ fiber label (tag i)
    have rare (l : L) : {i ∈ marked | tag i = l}.Countable := by
      by_contra many
      apply proper l
      intro small
      apply many
      apply small.mono
      intro i hi
      have h := tagWorks i hi.1
      rw [hi.2] at h
      exact power_mono (fun x hx ↦ ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩) h
    have ind : Nonempty Index := ⟨nonempty.choose⟩
    refine ⟨⟨Unit, ⟨fun _ ↦ ind.some, by intro j k _; exact Subsingleton.elim j k⟩,
      fun _ ↦ marked, fun _ ↦ block, fun _ ↦ tag, fun _ ↦ few, ?_, fun _ ↦ rare, ?_⟩⟩
    · intro _ _ _ x hx
      exact ⟨hx.1.1, hx.2⟩
    · intro B allowed big
      apply promote
      intro small
      apply big ()
      apply small.mono
      intro i hi
      apply power_mono _ (tagWorks i (allowed () hi))
      intro x hx
      exact ⟨mem_iUnion.mpr ⟨(),mem_iUnion₂.mpr ⟨i,hi,hx⟩⟩,hx.1.2⟩

theorem finite_power_plan (label : V → L) (n : ℕ) (A : Set V)
    (large : Power Index n A) (proper : ∀ l, ¬ Power Index n (A ∩ fiber label l)) :
    Nonempty (Plan label A (Power Index n)) := by
  classical
  induction n generalizing A with
  | zero =>
    obtain ⟨x,hx⟩ := large
    exact (proper (label x) ⟨x,hx,rfl⟩).elim
  | succ n ih =>
    obtain ⟨U, many, blocks, good, separated⟩ := large
    let cells (i : Index) := if i ∈ U then blocks i else ∅
    have large : Hit cells n A := by
      intro small
      apply many (small.mono ?_)
      intro i hi
      have h := good i hi
      exact power_mono (fun _ hx ↦ ⟨h.1 hx,by simpa only [cells, if_pos hi] using hx⟩) h.2
    have promote (B : Set V) (big : Hit cells n B) : Power Index (n + 1) B := by
      let W := {i | Power Index n (B ∩ cells i)}
      have ini (i : Index) (h : i ∈ W) : i ∈ U := by
        by_contra hi
        have : Power Index n (∅ : Set V) := by simpa only [W, mem_ofPred_eq, cells, if_neg hi, inter_empty] using h
        exact power_empty n this
      refine ⟨W, big, fun i ↦ B ∩ cells i, fun _ hi ↦ ⟨inter_subset_left,hi⟩, ?_⟩
      intro i hi j hj lt x hx y hy
      exact separated i (ini i hi) j (ini j hj) lt x (by simpa only [cells,if_pos (ini i hi)] using hx.2)
        y (by simpa only [cells,if_pos (ini j hj)] using hy.2)
    exact plan_from_hit label A cells n (Power Index (n+1)) large
      (fun l h ↦ proper l (promote _ h)) promote ih

theorem hit_plan (label : V → L) (A : Set V) (cells : Index → Set V) (n : ℕ)
    (large : Hit cells n A) (proper : ∀ l, ¬ Hit cells n (A ∩ fiber label l)) :
    Nonempty (Plan label A (Hit cells n)) :=
  plan_from_hit label A cells n (Hit cells n) large proper (fun _ h ↦ h)
    (finite_power_plan label n)

omit [LinearOrder V] in
/-- Allocate one option at a time. Globally fresh labels are possible
because each earlier label excludes only countably many options. -/
theorem separate {I : Type} (index : I ↪ Index) (label : V → L)
    (A : I → Set V) (goal : I → Set V → Prop) (plan : ∀ i, Plan label (A i) (goal i)) :
    ∃ B : I → Set V, (∀ i, B i ⊆ A i ∧ goal i (B i)) ∧
      ∀ i j, i ≠ j → Disjoint (label '' B i) (label '' B j) := by
  classical
  let Work := Σ i : I, (plan i).Job
  let Turn := Work × Index
  let workCode : Work ↪ Index := ⟨fun j ↦ pairIndex (index j.1, (plan j.1).code j.2), by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have h := pairIndex.injective he
    have ij : i = j := index.injective (congrArg Prod.fst h)
    subst j
    exact congrArg (Sigma.mk i) ((plan i).code.injective (congrArg Prod.snd h))⟩
  let code : Turn ↪ Index := (workCode.prodMap (Function.Embedding.refl Index)).trans pairIndex
  let before (a b : Turn) := code a < code b
  have wf : WellFounded before := InvImage.wf code wellFounded_lt
  let good (t : Turn) := (plan t.1.1).good t.1.2
  let tag (t : Turn) (a : Index) := (plan t.1.1).tag t.1.2 a
  have next (t : Turn) (previous : ∀ u, before u t → Index) :
      ∃ a ∈ good t, ∀ u (h : before u t), tag t a ≠ tag u (previous u h) := by
    let Earlier := {u : Turn // before u t}
    have early : {u : Turn | before u t}.Countable := (past_countable (code t)).preimage code.injective
    let _ : Countable Earlier := early.to_subtype
    let bad (u : Earlier) := {a ∈ good t | tag t a = tag u.val (previous u.val u.property)}
    have excluded : (⋃ u : Earlier, bad u).Countable :=
      countable_iUnion (fun u ↦ (plan t.1.1).rare t.1.2 (tag u.val (previous u.val u.property)))
    obtain ⟨a, yes, untouched⟩ := Set.not_subset.mp (show ¬ good t ⊆ ⋃ u : Earlier, bad u from
      fun sub ↦ (plan t.1.1).large t.1.2 (excluded.mono sub))
    exact ⟨a, yes, fun u h same ↦ untouched (mem_iUnion.mpr ⟨⟨u,h⟩,yes,same⟩)⟩
  let pick : Turn → Index := wf.fix (fun t previous ↦ (next t previous).choose)
  have spec (t : Turn) : pick t ∈ good t ∧
      ∀ u, before u t → tag t (pick t) ≠ tag u (pick u) := by
    have step : pick t = (next t (fun u _ ↦ pick u)).choose := WellFounded.fix_eq _ _ _
    rw [step]
    exact (next t (fun u _ ↦ pick u)).choose_spec
  have unique : Function.Injective (fun t : Turn ↦ tag t (pick t)) := by
    intro u v eq
    by_contra ne
    rcases lt_or_gt_of_ne (code.injective.ne ne) with uv | vu
    · exact (spec v).2 u uv eq.symm
    · exact (spec u).2 v vu eq
  let chosen (j : Work) := range (fun k : Index ↦ pick (j,k))
  have allowed (j : Work) : chosen j ⊆ (plan j.1).good j.2 := by
    rintro _ ⟨k,rfl⟩
    exact (spec (j,k)).1
  have many (j : Work) : ¬ (chosen j).Countable := by
    intro small
    have injective : Function.Injective (fun k : Index ↦ pick (j,k)) := by
      intro a b eq
      have eqTag : tag (j,a) (pick (j,a)) = tag (j,b) (pick (j,b)) := by
        change (plan j.1).tag j.2 (pick (j,a)) = (plan j.1).tag j.2 (pick (j,b))
        exact congrArg ((plan j.1).tag j.2) eq
      have eqTurn : ((j,a) : Turn) = (j,b) := unique eqTag
      exact congrArg Prod.snd eqTurn
    exact index_uncountable ((small.preimage injective).mono (by
      intro k _
      exact (show pick (j,k) ∈ chosen j from mem_range_self k)))
  let B (i : I) := ⋃ j : (plan i).Job, ⋃ a ∈ chosen ⟨i,j⟩, (plan i).block j a
  refine ⟨B, ?_, ?_⟩
  · intro i
    refine ⟨?_, (plan i).assemble (fun j ↦ chosen ⟨i,j⟩) (fun j ↦ allowed ⟨i,j⟩) (fun j ↦ many ⟨i,j⟩)⟩
    intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
    exact ((plan i).contained j a (allowed ⟨i,j⟩ ha) hx).1
  · intro i j different
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
    obtain ⟨d,hx⟩ := mem_iUnion.mp hx
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨e,hy⟩ := mem_iUnion.mp hy
    obtain ⟨b,hb,hy⟩ := mem_iUnion₂.mp hy
    have lx := ((plan i).contained d a (allowed ⟨i,d⟩ ha) hx).2
    have ly := ((plan j).contained e b (allowed ⟨j,e⟩ hb) hy).2
    obtain ⟨k,rfl⟩ := ha
    obtain ⟨l,rfl⟩ := hb
    have eqTag : tag (⟨i,d⟩,k) (pick (⟨i,d⟩,k)) = tag (⟨j,e⟩,l) (pick (⟨j,e⟩,l)) :=
      lx.symm.trans (same.symm.trans ly)
    have eq : ((⟨i,d⟩,k) : Turn) = (⟨j,e⟩,l) := unique eqTag
    exact different (congrArg (fun t : Turn ↦ t.1.1) eq)

theorem finite_power_separation {I : Type} (index : I ↪ Index) (label : V → L)
    (A : I → Set V) (n : I → ℕ) (large : ∀ i, Power Index (n i) (A i))
    (proper : ∀ i l, ¬ Power Index (n i) (A i ∩ fiber label l)) :
    ∃ B : I → Set V, (∀ i, B i ⊆ A i ∧ Power Index (n i) (B i)) ∧
      ∀ i j, i ≠ j → Disjoint (label '' B i) (label '' B j) :=
  separate index label A (fun i ↦ Power Index (n i))
    (fun i ↦ (finite_power_plan label (n i) (A i) (large i) (proper i)).some)

section Ordered

variable [WellFoundedLT V]

private theorem power_image {W : Type} [LinearOrder W] [WellFoundedLT W]
    (e : W ↪o V) (A : Set W) (n : ℕ) : Power Index n (e '' A) ↔ Power Index n A := by
  let i : A ≃o (e '' A) :=
    { Equiv.Set.imageOfInjOn e A e.injective.injOn with
      map_rel_iff' := fun {_ _} ↦ e.le_iff_le }
  rw [power_iff, power_iff, inheritedType, inheritedType, i.ordinalType_congr]

private def liftCell (R : DescendantRank.Array V) (i : Index) (j : Index) : Set V :=
  Subtype.val '' cell (R.column i) j

private theorem rank_as_hit (R : DescendantRank.Array V) (A : Set V) (i : Index) (n : ℕ) :
    R.rank A i n ↔ Hit (liftCell R i) (n+1) A := by
  have same (j : Index) :
      Subtype.val '' (R.part A i ∩ cell (R.column i) j) = A ∩ liftCell R i j := by
    ext x
    constructor
    · rintro ⟨v, ⟨a,b⟩, rfl⟩
      exact ⟨a, ⟨v,b,rfl⟩⟩
    · rintro ⟨a, v,b,rfl⟩
      exact ⟨v,⟨a,b⟩,rfl⟩
  have eq : {j | Power Index (n+1) (R.part A i ∩ cell (R.column i) j)} =
      {j | Power Index (n+1) (A ∩ liftCell R i j)} := by
    ext j
    have h := (power_image (OrderEmbedding.subtype (· ∈ cell R.row i))
      (R.part A i ∩ cell (R.column i) j) (n+1)).symm
    change Power Index (n+1) (R.part A i ∩ cell (R.column i) j) ↔
      Power Index (n+1) (Subtype.val '' (R.part A i ∩ cell (R.column i) j)) at h
    rwa [same] at h
  unfold DescendantRank.Array.rank Hit
  rw [eq]

/-- Rank requests may have different rows and different exponents.
The selected sets keep their ranks and have disjoint label sets. -/
theorem rank_separation {I : Type} (index : I ↪ Index) (R : DescendantRank.Array V)
    (label : V → L) (A : I → Set V) (row : I → Index) (n : I → ℕ)
    (large : ∀ i, R.rank (A i) (row i) (n i))
    (proper : ∀ i l, ¬ R.rank (A i ∩ {x | label x = l}) (row i) (n i)) :
    ∃ B : I → Set V, (∀ i, B i ⊆ A i ∧ R.rank (B i) (row i) (n i)) ∧
      ∀ i j, i ≠ j → Disjoint (label '' B i) (label '' B j) := by
  have plan (i : I) : Nonempty (Plan label (A i) (Hit (liftCell R (row i)) (n i + 1))) :=
    hit_plan label (A i) _ _ ((rank_as_hit R _ _ _).mp (large i))
      (fun l h ↦ proper i l ((rank_as_hit R _ _ _).mpr h))
  obtain ⟨B, good, disjoint⟩ := separate index label A _ (fun i ↦ (plan i).some)
  exact ⟨B, fun i ↦ ⟨(good i).1, (rank_as_hit R _ _ _).mpr (good i).2⟩, disjoint⟩

end Ordered

#print axioms finite_power_separation
#print axioms rank_separation

end
end Erdos601.LabelSeparation
