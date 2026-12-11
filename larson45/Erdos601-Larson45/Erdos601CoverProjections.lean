import Erdos601CoverCompression
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable

/-! Ancestor preimages between separated covers and finite ancestry at limits. -/
namespace Erdos601.CoverProjections
open Set Ordinal Erdos601.Adaptive Erdos601.VertexCover
noncomputable section
variable {V I : Type}

def pre (p : V → List V) (C S : Set V) : Set V := C ∩ reach p S

theorem ancestor_unique (p : V → List V) (C : Set V)
    (anti : GraphIndependent (pathComparability p) C) {x a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (pa : p a <+: p x) (pb : p b <+: p x) :
    a = b := by
  by_contra ne
  rcases le_total (p a).length (p b).length with h | h
  · apply anti ha hb
    refine Or.inl ⟨?_,ne⟩
    rw [List.prefix_iff_eq_take] at pa pb
    rw [pa,pb]
    exact List.take_prefix_take_left h
  · apply anti ha hb
    refine Or.inr ⟨?_,fun he ↦ ne he.symm⟩
    rw [List.prefix_iff_eq_take] at pa pb
    rw [pa,pb]
    exact List.take_prefix_take_left h

/-- The partial projection is defined by membership in a closed cone.
With separated rows the projected ancestor is strict. -/
def ancestor (p : V → List V) (A C : Set V) (c : C) : Option A := by
  classical
  exact if h : ∃ a : A, p a.val <+: p c.val then some h.choose else none

theorem ancestor_eq_some (p : V → List V) (A C : Set V)
    (anti : GraphIndependent (pathComparability p) A) (c : C) (a : A) :
    ancestor p A C c = some a ↔ p a.val <+: p c.val := by
  classical
  unfold ancestor
  by_cases h : ∃ a : A, p a.val <+: p c.val
  · rw [dif_pos h, Option.some.injEq]
    exact ⟨fun e ↦ e ▸ h.choose_spec, fun hx ↦ Subtype.ext
      (ancestor_unique p A anti h.choose.property a.property h.choose_spec hx)⟩
  · rw [dif_neg h]
    simp only [reduceCtorEq, false_iff]
    exact fun hx ↦ h ⟨a,hx⟩

def Oriented [LT I] (p : V → List V) (row : V → I) (Z : Set V) : Prop :=
  ∀ b ∈ Z, ∀ c ∈ Z, PathAncestor p b c → row b < row c

def Separated [LT I] (row : V → I) (A C : Set V) : Prop :=
  ∀ b ∈ A, ∀ c ∈ C, row b < row c

theorem pre_image (p : V → List V) (A C : Set V)
    (anti : GraphIndependent (pathComparability p) A) (S : Set A) :
    Subtype.val '' {c : C | ∃ a ∈ S, ancestor p A C c = some a} =
      pre p C (Subtype.val '' S) := by
  ext x
  constructor
  · rintro ⟨c,⟨a,ha,h⟩,rfl⟩
    exact ⟨c.property,mem_iUnion₂.mpr ⟨a.val,⟨a,ha,rfl⟩,
      (ancestor_eq_some p A C anti c a).mp h⟩⟩
  · rintro ⟨hx,h⟩
    obtain ⟨_,⟨a,ha,rfl⟩,ax⟩ := mem_iUnion₂.mp h
    exact ⟨⟨x,hx⟩,⟨a,ha,(ancestor_eq_some p A C anti ⟨x,hx⟩ a).mpr ax⟩,rfl⟩

theorem reach_pre [LinearOrder I] (p : V → List V) (row : V → I) (Z A C : Set V)
    (subA : A ⊆ Z) (subC : C ⊆ Z) (orient : Oriented p row Z)
    (sep : Separated row A C) :
    reach p (pre p C A) = reach p A ∩ reach p C := by
  have eq : C ∩ reach p (A ∩ pastOf p C) = pre p C A := by
    apply Subset.antisymm
    · rintro c ⟨hc,h⟩
      obtain ⟨a,ha,hac⟩ := mem_iUnion₂.mp h
      exact ⟨hc,mem_iUnion₂.mpr ⟨a,ha.1,hac⟩⟩
    · rintro c ⟨hc,h⟩
      obtain ⟨a,ha,hac⟩ := mem_iUnion₂.mp h
      have ne : a ≠ c := fun e ↦ (sep a ha c hc).ne (congrArg row e)
      exact ⟨hc,mem_iUnion₂.mpr ⟨a,⟨ha,c,hc,hac,ne⟩,hac⟩⟩
  simpa only [eq] using (intersection_reference p row Z A C subA subC orient sep).symm

theorem pre_comp_exact [LinearOrder I] (p : V → List V) (row : V → I) (Z A C D : Set V)
    (subA : A ⊆ Z) (subC : C ⊆ Z) (orient : Oriented p row Z)
    (sep : Separated row A C) :
    pre p D (pre p C A) = pre p D A ∩ pre p D C := by
  change D ∩ reach p (pre p C A) = (D ∩ reach p A) ∩ (D ∩ reach p C)
  rw [reach_pre p row Z A C subA subC orient sep]
  ext x
  simp only [mem_inter_iff]
  tauto

section Ordinals
variable [LinearOrder V] [WellFoundedLT V]

def Global (p : V → List V) (X C : Set V) : Prop :=
  inheritedType (rest p X C) < threshold

def Null (p : V → List V) (X A : Set V) : Prop :=
  inheritedType (X ∩ reach p A) < threshold

theorem null_mono (p : V → List V) (X : Set V) {A B : Set V} (h : A ⊆ B)
    (small : Null p X B) : Null p X A := by
  apply (type_mono ?_).trans_lt small
  rintro x ⟨hx,hy⟩
  obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp hy
  exact ⟨hx,mem_iUnion₂.mpr ⟨b,h hb,hbx⟩⟩

theorem small_union {A B X : Set V} (aX : A ⊆ X) (bX : B ⊆ X)
    (top : inheritedType X ≤ threshold)
    (smallA : inheritedType A < threshold) (smallB : inheritedType B < threshold) :
    inheritedType (A ∪ B) < threshold := by
  refine lt_of_le_of_ne ((type_mono (union_subset aX bX)).trans top) ?_
  exact fun h ↦ (full_union _ _ h).elim smallA.ne smallB.ne

theorem null_union (p : V → List V) (X A B : Set V) (top : inheritedType X ≤ threshold)
    (ha : Null p X A) (hb : Null p X B) : Null p X (A ∪ B) := by
  have eq : X ∩ reach p (A ∪ B) = (X ∩ reach p A) ∪ (X ∩ reach p B) := by
    ext x
    simp only [reach, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hx,i,hi,h⟩
      exact hi.elim (fun hl ↦ Or.inl ⟨hx,i,hl,h⟩) (fun hr ↦ Or.inr ⟨hx,i,hr,h⟩)
    · rintro (⟨hx,i,hi,h⟩ | ⟨hx,i,hi,h⟩)
      · exact ⟨hx,i,Or.inl hi,h⟩
      · exact ⟨hx,i,Or.inr hi,h⟩
  unfold Null at *
  rw [eq]
  exact small_union inter_subset_left inter_subset_left top ha hb

theorem undefined_null [LinearOrder I] (p : V → List V) (row : V → I) (Z X A C : Set V)
    (subA : A ⊆ Z) (subC : C ⊆ Z) (orient : Oriented p row Z)
    (sep : Separated row A C) (anti : GraphIndependent (pathComparability p) C)
    (globalA : Global p X A) : Null p X (C \ reach p A) := by
  apply (type_mono ?_).trans_lt globalA
  rintro x ⟨hx,hy⟩
  obtain ⟨c,hc,hcx⟩ := mem_iUnion₂.mp hy
  refine ⟨hx,fun ax ↦ ?_⟩
  have h : x ∈ reach p (pre p C A) := by
    rw [reach_pre p row Z A C subA subC orient sep]
    exact ⟨ax,mem_iUnion₂.mpr ⟨c,hc.1,hcx⟩⟩
  obtain ⟨d,hd,hdx⟩ := mem_iUnion₂.mp h
  have e := ancestor_unique p C anti hc.1 hd.1 hcx hdx
  exact hc.2 (e.symm ▸ hd.2)

theorem null_pre_iff [LinearOrder I] (p : V → List V) (row : V → I) (Z X A C : Set V)
    (subA : A ⊆ Z) (subC : C ⊆ Z) (orient : Oriented p row Z)
    (sep : Separated row A C) (top : inheritedType X ≤ threshold)
    (globalC : Global p X C) :
    Null p X (pre p C A) ↔ Null p X A := by
  unfold Null
  rw [reach_pre p row Z A C subA subC orient sep]
  constructor
  · intro h
    have sub : X ∩ reach p A ⊆ (X ∩ (reach p A ∩ reach p C)) ∪ rest p X C := by
      intro x hx
      by_cases hc : x ∈ reach p C
      · exact Or.inl ⟨hx.1,hx.2,hc⟩
      · exact Or.inr ⟨hx.1,hc⟩
    exact (type_mono sub).trans_lt (small_union inter_subset_left sdiff_subset top h globalC)
  · intro h
    have sub : X ∩ (reach p A ∩ reach p C) ⊆ X ∩ reach p A := fun _ hx ↦ ⟨hx.1,hx.2.1⟩
    exact (type_mono sub).trans_lt h

theorem composition_null [LinearOrder I] (p : V → List V) (row : V → I)
    (Z X A C D : Set V)
    (subA : A ⊆ Z) (subC : C ⊆ Z) (subD : D ⊆ Z) (orient : Oriented p row Z)
    (sepAC : Separated row A C) (sepCD : Separated row C D)
    (antiD : GraphIndependent (pathComparability p) D) (globalC : Global p X C) :
    Null p X (pre p D A \ pre p D (pre p C A)) := by
  apply null_mono p X _ (undefined_null p row Z X C D subC subD orient sepCD antiD globalC)
  rw [pre_comp_exact p row Z A C D subA subC orient sepAC]
  rintro x ⟨hx,hn⟩
  exact ⟨hx.1, fun hc ↦ hn ⟨hx,hx.1,hc⟩⟩

/-- A later reference cover misses some member of a finite family of
earlier covers only on an ideal-small subset of the reference cover. -/
theorem finite_reference_coverage {J : Type} [LinearOrder I]
    (p : V → List V) (row : V → I) (Z X D : Set V) (C : J → Set V)
    (F : Finset J) (top : inheritedType X ≤ threshold)
    (subD : D ⊆ Z) (orient : Oriented p row Z)
    (antiD : GraphIndependent (pathComparability p) D)
    (earlier : ∀ i ∈ F, C i ⊆ Z ∧ Separated row (C i) D ∧ Global p X (C i)) :
    Null p X {c ∈ D | ∃ i ∈ F, c ∉ reach p (C i)} := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have e : {c ∈ D | ∃ i ∈ (∅ : Finset J), c ∉ reach p (C i)} = ∅ := by simp
    unfold Null
    rw [e]
    have h : X ∩ reach p (∅ : Set V) = ∅ := by simp [reach]
    rw [h]
    exact lt_of_le_of_ne ((type_mono (empty_subset X)).trans top) (small_ne countable_empty)
  | @insert i F hi ih =>
    have e : {c ∈ D | ∃ j ∈ insert i F, c ∉ reach p (C j)} =
        (D \ reach p (C i)) ∪ {c ∈ D | ∃ j ∈ F, c ∉ reach p (C j)} := by
      ext c
      simp only [mem_ofPred_eq,Finset.mem_insert,mem_union,mem_sdiff]
      aesop
    rw [e]
    obtain ⟨sub,sep,glob⟩ := earlier i (Finset.mem_insert_self _ _)
    exact null_union p X _ _ top
      (undefined_null p row Z X (C i) D sub subD orient sep antiD glob)
      (ih (fun j hj ↦ earlier j (Finset.mem_insert_of_mem hj)))

/-- A finite family of earlier global covers in an allowed region forces
at least that many distinct strict ancestors in the region, modulo the
later cover's ideal. -/
theorem reference_multiplicity {J : Type} [LinearOrder I]
    (p : V → List V) (last : ∀ b, (p b).getLast? = some b)
    (row : V → I) (Z X D allowed : Set V) (C : J → Set V)
    (F : Finset J) (top : inheritedType X ≤ threshold)
    (subD : D ⊆ Z) (orient : Oriented p row Z)
    (antiD : GraphIndependent (pathComparability p) D)
    (disj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (in_allowed : ∀ i ∈ F, C i ⊆ allowed)
    (earlier : ∀ i ∈ F, C i ⊆ Z ∧ Separated row (C i) D ∧ Global p X (C i)) :
    Null p X {c ∈ D | {b ∈ allowed | PathAncestor p b c}.ncard < F.card} := by
  classical
  apply null_mono p X _ (finite_reference_coverage p row Z X D C F top subD orient antiD earlier)
  rintro c ⟨hc,lt⟩
  refine ⟨hc,?_⟩
  by_contra! all
  have candidates (i : ↥F) : ∃ b ∈ C i.val, p b <+: p c := by
    obtain ⟨b,hb,bc⟩ := mem_iUnion₂.mp (all i.val i.property)
    exact ⟨b,hb,bc⟩
  choose f mem path using candidates
  let T : Set V := {b ∈ allowed | PathAncestor p b c}
  have fin : T.Finite := (List.finite_toSet (p c)).subset
    (fun b hb ↦ hb.2.1.subset (List.mem_of_getLast? (last b)))
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (disj ne) (mem i) (eq.symm ▸ mem j)
  have bound := Set.ncard_le_ncard_of_injOn (s := (univ : Set ↥F)) (t := T) f
    (fun i _ ↦ ⟨in_allowed _ i.property (mem i),path i,
      fun he ↦ ((earlier _ i.property).2.1 _ (mem i) c hc).ne (congrArg row he)⟩)
    inj.injOn fin
  exact lt.not_ge (by simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] using bound)

end Ordinals

def hits (p : V → List V) (C : I → Set V) (x : V) : Set I :=
  {i | x ∈ reach p (C i)}

theorem finite_hits (p : V → List V) (last : ∀ b, (p b).getLast? = some b)
    (C : I → Set V) (disj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (x : V) :
    (hits p C x).Finite := by
  have small (b : V) : {i | b ∈ C i}.Subsingleton := by
    intro i hi j hj
    by_contra n
    exact Set.disjoint_left.mp (disj n) hi hj
  apply ((List.finite_toSet (p x)).biUnion (fun b _ ↦ (small b).finite)).subset
  intro i hi
  obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp hi
  exact mem_iUnion₂.mpr ⟨b,hbx.subset (List.mem_of_getLast? (last b)),hb⟩

/-- A countable collection of covers yields only countably many complete
finite patterns of actual cover ancestors, including a possible self-hit. -/
theorem countable_patterns (p : V → List V) (last : ∀ b, (p b).getLast? = some b)
    (C : I → Set V) (J : Set I) (hj : J.Countable) (hc : ∀ i ∈ J, (C i).Countable) :
    (Set.range (fun x ↦ {b ∈ ⋃ i ∈ J, C i | p b <+: p x})).Countable := by
  apply (Set.countable_ofPred_finite_subset (hj.biUnion hc)).mono
  rintro S ⟨x,rfl⟩
  exact ⟨(List.finite_toSet (p x)).subset (fun b hb ↦ hb.2.subset
    (List.mem_of_getLast? (last b))),inter_subset_left⟩

theorem countable_truncations {T A L : Type*} (K : Set A) (count : K.Countable)
    (P : Set T) (trunc : T → L) (code : A → L)
    (witness : ∀ t ∈ P, ∃ a ∈ K, code a = trunc t) :
    (trunc '' P).Countable := by
  apply (count.image code).mono
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨a,ha,eq⟩ := witness t ht
  exact ⟨a,ha,eq⟩

section Ordinals
variable [LinearOrder V] [WellFoundedLT V]

theorem finite_coverage (p : V → List V) (X : Set V) (C : I → Set V) (F : Finset I)
    (top : inheritedType X ≤ threshold) (all : ∀ i ∈ F, Global p X (C i)) :
    inheritedType {x ∈ X | ∃ i ∈ F, i ∉ hits p C x} < threshold := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have eq : {x ∈ X | ∃ i ∈ (∅ : Finset I), i ∉ hits p C x} = ∅ := by simp
    rw [eq]
    exact lt_of_le_of_ne ((type_mono (empty_subset X)).trans top) (small_ne countable_empty)
  | @insert a F ha ih =>
    have eq : {x ∈ X | ∃ i ∈ insert a F, i ∉ hits p C x} =
        rest p X (C a) ∪ {x ∈ X | ∃ i ∈ F, i ∉ hits p C x} := by
      ext x
      simp only [mem_ofPred_eq, Finset.mem_insert, mem_union, mem_sdiff, rest]
      change (x ∈ X ∧ ∃ i, (i = a ∨ i ∈ F) ∧ i ∉ hits p C x) ↔
        (x ∈ X ∧ a ∉ hits p C x) ∨ (x ∈ X ∧ ∃ i ∈ F, i ∉ hits p C x)
      aesop
    rw [eq]
    exact small_union sdiff_subset (fun _ hx ↦ hx.1) top (all a (Finset.mem_insert_self _ _))
      (ih (fun i hi ↦ all i (Finset.mem_insert_of_mem hi)))

/-- For any fixed n, the set having fewer than n ancestors from distinct
covers is small. This does not assert a countable intersection is large. -/
theorem global_multiplicity [Infinite I] (p : V → List V)
    (last : ∀ b, (p b).getLast? = some b) (X : Set V) (C : I → Set V)
    (disj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (top : inheritedType X ≤ threshold) (all : ∀ i, Global p X (C i)) (n : ℕ) :
    inheritedType {x ∈ X | (hits p C x).ncard < n} < threshold := by
  classical
  obtain ⟨F,card⟩ := Finset.exists_card_eq (α := I) n
  apply (type_mono ?_).trans_lt (finite_coverage p X C F top (fun i _ ↦ all i))
  intro x hx
  refine ⟨hx.1,?_⟩
  by_contra! h
  have q := Set.ncard_le_ncard (show (F : Set I) ⊆ hits p C x from h) (finite_hits p last C disj x)
  rw [Set.ncard_coe_finset,card] at q
  exact hx.2.not_ge q

omit [LinearOrder V] [WellFoundedLT V] in
theorem undefined_union (p : V → List V) (last : ∀ b, (p b).getLast? = some b)
    (C : I → Set V) (disj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (D : Set V) (J : Set I) (inf : J.Infinite) :
    (⋃ i ∈ J, D \ reach p (C i)) = D := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    exact hxi.1
  · intro x hx
    have sub : ¬ J ⊆ hits p C x := fun h ↦ inf ((finite_hits p last C disj x).subset h)
    obtain ⟨i,hi,notHit⟩ := Set.not_subset.mp sub
    exact mem_iUnion₂.mpr ⟨i,hi,hx,notHit⟩

end Ordinals
end
end Erdos601.CoverProjections

#print axioms Erdos601.CoverProjections.ancestor_eq_some
#print axioms Erdos601.CoverProjections.pre_image
#print axioms Erdos601.CoverProjections.undefined_null
#print axioms Erdos601.CoverProjections.null_pre_iff
#print axioms Erdos601.CoverProjections.pre_comp_exact
#print axioms Erdos601.CoverProjections.composition_null
#print axioms Erdos601.CoverProjections.finite_reference_coverage
#print axioms Erdos601.CoverProjections.reference_multiplicity
#print axioms Erdos601.CoverProjections.countable_patterns
#print axioms Erdos601.CoverProjections.countable_truncations
#print axioms Erdos601.CoverProjections.global_multiplicity
#print axioms Erdos601.CoverProjections.undefined_union
