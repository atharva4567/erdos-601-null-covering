import Erdos601Adaptive
import Erdos601CohenRows

/-! The general argument relative to countable deletion, and a direct proof
for earlier-contact arrays. Closed cones include the vertex itself. -/
namespace Erdos601.VertexCover
open Set Ordinal Erdos601.Adaptive
open scoped Ordinal Cardinal
noncomputable section
variable {V : Type} [LinearOrder V] [WellFoundedLT V]

def cone (p : V → List V) (b : V) : Set V := {x | p b <+: p x}
def rest (p : V → List V) (X B : Set V) := X \ ⋃ b ∈ B, cone p b
def covers (p : V → List V) : Prop :=
  ∀ X : Set V, inheritedType X = threshold →
    ∃ B ⊆ X, B.Countable ∧ inheritedType (rest p X B) < threshold
def negative (p : V → List V) : Prop :=
  ¬ ∃ A : Set V, GraphIndependent (pathComparability p) A ∧ inheritedType A = threshold

omit [LinearOrder V] [WellFoundedLT V] in
theorem minimal_map (p : V → List V) (inj : Function.Injective p) (X : Set V) :
    ∃ f : V → V, (∀ x ∈ X, f x ∈ X ∧ p (f x) <+: p x) ∧
    ∀ x ∈ X, ∀ y ∈ X, p x <+: p y → f x = f y := by
  classical
  let P (x : V) (n : ℕ) := ∃ b ∈ X, p b <+: p x ∧ (p b).length = n
  have ex (x : V) (hx : x ∈ X) : ∃ n, P x n := ⟨_,x,hx,List.prefix_rfl,rfl⟩
  let f := fun x ↦ if hx : x ∈ X then (Nat.find_spec (ex x hx)).choose else x
  have spec (x) (hx : x ∈ X) : f x ∈ X ∧ p (f x) <+: p x ∧
      ∀ b ∈ X, p b <+: p x → (p (f x)).length ≤ (p b).length := by
    dsimp only [f]
    rw [dif_pos hx]
    obtain ⟨h1,h2,h3⟩ := (Nat.find_spec (ex x hx)).choose_spec
    exact ⟨h1,h2,fun b hb le ↦ h3.le.trans (Nat.find_min' (ex x hx) ⟨b,hb,le,rfl⟩)⟩
  refine ⟨f,fun x hx ↦ ⟨(spec x hx).1,(spec x hx).2.1⟩,?_⟩
  intro x hx y hy xy
  obtain ⟨fx,px,mx⟩ := spec x hx
  obtain ⟨fy,py,my⟩ := spec y hy
  have ly := my _ fx (px.trans xy)
  have pref {a b c : List V} (ha : a <+: c) (hb : b <+: c) (hle : a.length ≤ b.length) :
      a <+: b := by
    rw [List.prefix_iff_eq_take] at ha hb
    rw [ha,hb]
    exact List.take_prefix_take_left hle
  have yx := pref py xy (ly.trans px.length_le)
  exact inj ((pref py (px.trans xy) ly).eq_of_length
    (le_antisymm ly (mx _ fy yx))).symm

/-- Countable deletion, stated for partitions of full subsets by
vertex-valued labels. This is the instance of line 1279 used below. -/
def deletion (G : SimpleGraph V) : Prop :=
  Rayless G → (¬ ∃ A : Set V, GraphIndependent G A ∧ inheritedType A = threshold) →
  ∀ X : Set V, inheritedType X = threshold → ∀ f : V → V,
    (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → f x = f y) →
    ∃ J : Set V, J.Countable ∧ inheritedType {x ∈ X | f x ∉ J} < threshold

theorem converse (p : V → List V) (h : covers p) : negative p := by
  rintro ⟨A,anti,full⟩
  obtain ⟨B,sub,sm,lt⟩ := h A full
  have eq : rest p A B ∪ B = A := by
    refine Subset.antisymm (union_subset sdiff_subset sub) ?_
    intro x hx
    by_cases xb : x ∈ B
    · exact Or.inr xb
    refine Or.inl ⟨hx,fun hu ↦ ?_⟩
    obtain ⟨b,hb,pre⟩ := mem_iUnion₂.mp hu
    exact anti (sub hb) hx (Or.inl ⟨pre,fun e ↦ xb (e ▸ hb)⟩)
  exact (full_union _ _ (eq.symm ▸ full : inheritedType (rest p A B ∪ B) = threshold)).elim
    lt.ne (small_ne sm)

theorem characterization_of_deletion (p : V → List V) (inj : Function.Injective p)
    (ray : Rayless (pathComparability p)) (del : deletion (pathComparability p)) :
    negative p ↔ covers p := by
  refine ⟨fun neg X full ↦ ?_,converse p⟩
  obtain ⟨f,hf,coh⟩ := minimal_map p inj X
  obtain ⟨J,small,lt⟩ := del ray neg X full f (fun x hx y hy edge ↦
    edge.elim (fun h ↦ coh x hx y hy h.1) (fun h ↦ (coh y hy x hx h.1).symm))
  refine ⟨J ∩ X,inter_subset_right,small.mono inter_subset_left,lt_of_le_of_lt
    (type_mono ?_) lt⟩
  intro x hx
  exact ⟨hx.1,fun h ↦ hx.2 (mem_iUnion₂.mpr ⟨f x,⟨h,(hf x hx.1).1⟩,(hf x hx.1).2⟩)⟩


/-- All strict ancestors used by a bounded initial segment. -/
def used (p : V → List V) (b : V) : Set V :=
  {y | ∃ x ≤ b, PathAncestor p y x}

abbrev S : Ordinal.{0} := (ω₁ : Ordinal) ^ (ω + 1 : Ordinal)

private theorem factor : threshold.{0} = S * ω₁ := by
  unfold threshold S
  rw [show (ω + 2 : Ordinal.{0}) = (ω + 1) + 1 by rw [add_assoc, one_add_one_eq_two],
    opow_add, opow_one]

private theorem sp : 0 < S :=
  opow_pos _ (zero_lt_one.trans (one_lt_omega0.trans omega0_lt_omega_one))

private theorem many (A : Set V) (h : inheritedType A = threshold)
    (p : V → List V) (locality : ∀ b, (used p b).Countable) :
    ∃ b : V, ∃ D ⊆ A, (∀ x ∈ D, x ≤ b) ∧ GraphIndependent (pathComparability p) D ∧
      S ≤ inheritedType D := by
  classical
  have st : S < typeLT A := by
    rw [show typeLT A = threshold from h,factor]
    simpa only [mul_one] using (isNormal_mul_right sp).strictMono
      (one_lt_omega0.trans omega0_lt_omega_one)
  let a : A := enum LT.lt ⟨S,st⟩
  let B : Set V := {x ∈ A | x < a.val}
  have be : inheritedType B = S := by
    let f : Iio a ≃o B :=
      { toFun := fun x ↦ ⟨x.val.val,x.val.property,x.property⟩
        invFun := fun x ↦ ⟨⟨x.val,x.property.1⟩,x.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [inheritedType, ← f.ordinalType_congr, type_Iio_lt]
    exact typein_enum LT.lt _
  let D := B \ used p a.val
  refine ⟨a.val,D,fun _ hx ↦ hx.1.1,fun _ hx ↦ hx.1.2.le,?_,?_⟩
  · intro x y hx hy e
    exact e.elim (fun u ↦ hx.2 ⟨y,hy.1.2.le,u⟩) (fun u ↦ hy.2 ⟨x,hx.1.2.le,u⟩)
  · have pe : S = (ω : Ordinal.{0}) ^ (ω₁ * (ω + 1)) := by
      have hk : (ω : Ordinal.{0}) ^ ω₁ = ω₁ := by
        apply le_antisymm
        · apply (opow_le_of_isSuccLimit omega0_ne_zero (Cardinal.isSuccLimit_omega 1)).2
          intro u hu
          exact (isPrincipal_opow_omega 1 omega0_lt_omega_one hu).le
        · exact right_le_opow _ one_lt_omega0
      rw [opow_mul,hk]
    have eq : D ∪ (B ∩ used p a.val) = B := by
      ext x
      simp only [D,mem_union,mem_sdiff,mem_inter_iff]
      tauto
    have sm : inheritedType (B ∩ used p a.val) < S := by
      apply lt_of_lt_of_le (b := ω₁)
      · apply Cardinal.lt_omega_iff_card_lt.mpr
        rw [inheritedType,card_type]
        exact Cardinal.lt_aleph_one_iff.mpr (Cardinal.le_aleph0_iff_set_countable.mpr
          ((locality a.val).mono inter_subset_right))
      · have h1 : (1 : Ordinal.{0}) ≤ ω + 1 := le_add_self
        simpa only [S,opow_one] using (isNormal_opow
          (one_lt_omega0.trans omega0_lt_omega_one)).monotone h1
    rw [← eq,pe] at be
    rw [pe] at sm ⊢
    exact ((omega_power_union _ _ _ be).resolve_right sm.ne).ge

/-- No deletion lemma and no forcing hypotheses. The locality condition
holds for the induced earlier-contact array with its inherited order. -/
theorem characterization_local (p : V → List V) (inj : Function.Injective p)
    (ambient : typeLT V = threshold) (locality : ∀ b, (used p b).Countable) :
    negative p ↔ covers p := by
  classical
  refine ⟨fun neg X full ↦ ?_,converse p⟩
  by_contra fail
  have top (D : Set V) : inheritedType D ≤ threshold :=
    (OrderEmbedding.subtype (· ∈ D)).ltEmbedding.ordinal_type_le.trans ambient.le
  obtain ⟨f,hf,coh⟩ := minimal_map p inj X
  let M := {x ∈ X | f x = x}
  have edge_eq {x y} (hx : x ∈ X) (hy : y ∈ X) (e : (pathComparability p).Adj x y) :
      f x = f y := e.elim (fun v ↦ coh _ hx _ hy v.1) (fun v ↦ (coh _ hy _ hx v.1).symm)
  have anti : GraphIndependent (pathComparability p) M := by
    intro x y hx hy e
    exact e.ne (hx.2.symm.trans ((edge_eq hx.1 hy.1 e).trans hy.2))
  have good (B : Set V) (bc : B.Countable) :
      inheritedType {x ∈ X | f x ≠ x ∧ f x ∉ B} = threshold := by
    let A := {x ∈ X | f x ≠ x ∧ f x ∉ B}
    have sub : rest p X (B ∩ X) ⊆ A ∪ M := by
      intro x hx
      by_cases he : f x = x
      · exact Or.inr ⟨hx.1,he⟩
      exact Or.inl ⟨hx.1,he,fun hb ↦ hx.2 (mem_iUnion₂.mpr
        ⟨f x,⟨hb,(hf _ hx.1).1⟩,(hf _ hx.1).2⟩)⟩
    have eq : inheritedType (A ∪ M) = threshold := by
      refine le_antisymm (top _) (le_of_not_gt ?_)
      exact fun lt ↦ fail ⟨_,inter_subset_right,bc.mono inter_subset_left,
        (type_mono sub).trans_lt lt⟩
    exact (full_union _ _ eq).resolve_right (fun h ↦ neg ⟨M,anti,h⟩)
  let Batch := {z : V × Set V // z.2 ⊆ X ∧ (∀ x ∈ z.2, f x ≠ x ∧ x ≤ z.1) ∧
    GraphIndependent (pathComparability p) z.2 ∧ S ≤ inheritedType z.2}
  have next (i : Index) (g : ∀ j : Index, j < i → Batch) :
      ∃ z : Batch, ∀ j (lt : j < i), ∀ x ∈ z.val.2, f x ∉ used p (g j lt).val.1 := by
    let B := ⋃ j : Iio i, used p (g j.val j.property).val.1
    let _ := (past_countable i).to_subtype
    obtain ⟨b,D,sub,bd,ind,sz⟩ := many _ (good B (countable_iUnion fun _ ↦ locality _)) p locality
    refine ⟨⟨(b,D),fun x hx ↦ (sub hx).1,fun x hx ↦ ⟨(sub hx).2.1,bd _ hx⟩,ind,sz⟩,?_⟩
    exact fun j lt x hx ↦ fun h ↦ (sub hx).2.2 (mem_iUnion.mpr ⟨⟨j,lt⟩,h⟩)
  let g := wellFounded_lt.fix (C := fun _ : Index ↦ Batch) (fun i h ↦ (next i h).choose)
  let D := fun i ↦ (g i).val.2
  have spec (i j : Index) (ij : i < j) (y) (hy : y ∈ D j) :
      f y ∉ used p (g i).val.1 := by
    have eq : g j = (next j (fun l _ ↦ g l)).choose := WellFounded.fix_eq _ _ _
    exact (next j (fun l _ ↦ g l)).choose_spec i ij y
      (by change y ∈ (g j).val.2 at hy; rw [eq] at hy; exact hy)
  have pre (i : Index) (x) (hx : x ∈ D i) : PathAncestor p (f x) x :=
    ⟨(hf x ((g i).property.1 hx)).2,((g i).property.2.1 x hx).1⟩
  have sep (i j : Index) (lt : i < j) (x) (hx : x ∈ D i) (y) (hy : y ∈ D j) :
      x < y ∧ f x ≠ f y := by
    have ny := spec i j lt y hy
    have bd := ((g i).property.2.1 x hx).2
    exact ⟨lt_of_not_ge fun le ↦ ny ⟨y,le.trans bd,pre j y hy⟩,
      fun eq ↦ ny ⟨x,bd,eq ▸ pre i x hx⟩⟩
  let U := ⋃ i, D i
  apply neg
  refine ⟨U,?_,le_antisymm (top _) ?_⟩
  · intro x y hx hy e
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have eq := edge_eq ((g i).property.1 hi) ((g j).property.1 hj) e
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (sep i j lt x hi y hj).2 eq
    · exact (g i).property.2.2.1 hi hj e
    · exact (sep j i gt y hj x hi).2 eq.symm
  · have emb (i : Index) : Nonempty ((@LT.lt S.ToType _) ↪r (@LT.lt (D i) _)) := by
      apply type_le_iff'.mp
      rw [type_toType]
      exact (g i).property.2.2.2
    let e := fun i ↦ (emb i).some
    let w : Index × S.ToType → U := fun z ↦ ⟨(e z.1 z.2).val,
      mem_iUnion.mpr ⟨z.1,(e z.1 z.2).property⟩⟩
    have h : type (Prod.Lex (@LT.lt Index _) (@LT.lt S.ToType _)) ≤ typeLT U := by
      apply (RelEmbedding.ofMonotone w ?_).ordinal_type_le
      intro x y hxy
      cases hxy with
      | @left i a j b lt => exact (sep i j lt _ (e i a).property _ (e j b).property).1
      | right i lt => exact (e i).map_rel_iff.mpr lt
    rw [type_prod_lex,type_toType,type_toType,← factor] at h
    exact h
end
end Erdos601.VertexCover
#print axioms Erdos601.VertexCover.minimal_map
#print axioms Erdos601.VertexCover.converse
#print axioms Erdos601.VertexCover.characterization_of_deletion
#print axioms Erdos601.VertexCover.characterization_local
