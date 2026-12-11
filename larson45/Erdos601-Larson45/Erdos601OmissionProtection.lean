import Erdos601NullCovering
import Mathlib.SetTheory.Cardinal.Regular

namespace Erdos601.OmissionProtection

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

/-- Each disjoint exclusion met by a contact set uses a different contact. -/
theorem omissions_card_le {I V W : Type u} (f : V → Set W) (D : I → Set W)
    (disjoint : Pairwise fun i j => Disjoint (D i) (D j)) (x : V) :
    #({i | ¬ Disjoint (f x) (D i)} : Set I) ≤ #(f x) := by
  classical
  have witness (i : {i | ¬ Disjoint (f x) (D i)}) : ∃ y : f x, y.val ∈ D i.val := by
    obtain ⟨y, hy, hD⟩ := Set.not_disjoint_iff.mp i.property
    exact ⟨⟨y, hy⟩, hD⟩
  choose contact meets using witness
  apply Cardinal.mk_le_of_injective (f := contact)
  intro i j same
  by_contra ne
  have distinct : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
  exact Set.disjoint_left.mp (disjoint distinct) (meets i) (by rw [same]; exact meets j)

def HasCover {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (I : Type u) (χ : Cardinal.{u}) (target : Ordinal.{u}) : Prop :=
  ∃ S : I → Set V, (∀ i, inheritedType (S i) < target) ∧
    ∀ x, #({i | x ∉ S i} : Set I) < χ

def Protects {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    (f : V → Set W) (c : Cardinal.{u}) (target : Ordinal.{u}) (K : Set W) : Prop :=
  ∀ D : Set W, #D < c → Disjoint D K →
    target ≤ inheritedType {x | Disjoint (f x) D}

/-- For a regular protection budget, the exact obstruction to universal
protection by one small set is an indexed smaller-piece omission cover. -/
theorem no_cover_iff_protection {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    (c χ : Cardinal.{u}) (regular : c.IsRegular) (labels : c.ord.ToType ↪ W)
    (target : Ordinal.{u}) :
    (¬ HasCover (V := V) c.ord.ToType χ target) ↔
      ∀ f : V → Set W, (∀ x, #(f x) < χ) →
        ∃ K : Set W, #K < c ∧ Protects f c target K := by
  classical
  constructor
  · intro noCover f width
    by_contra failure
    let Small := {D : Set W // #D < c}
    have bad (K : Small) : ∃ D : Small, Disjoint D.val K.val ∧
        inheritedType {x | Disjoint (f x) D.val} < target := by
      by_contra none
      apply failure
      refine ⟨K.val, K.property, fun D hD disjoint => ?_⟩
      exact le_of_not_gt fun tooSmall => none ⟨⟨D, hD⟩, disjoint, tooSmall⟩
    let I := c.ord.ToType
    have earlier (i : I) : #(Iio i : Set I) < c := by
      simpa [I] using (Cardinal.mk_Iio_lt i (by simp [I]))
    let past (i : I) (prev : ∀ j : I, j < i → Small) : Small :=
      ⟨⋃ j : Iio i, (prev j.val j.property).val,
        (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regular (earlier i)).2
          fun j => (prev j.val j.property).property⟩
    let next (i : I) (prev : ∀ j : I, j < i → Small) : Small :=
      (bad (past i prev)).choose
    let wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
    let chosen : I → Small := wf.fix (C := fun _ => Small) next
    let D (i : I) := (chosen i).val
    have step (i : I) : Disjoint (D i) (⋃ j : Iio i, D j.val) ∧
        inheritedType {x | Disjoint (f x) (D i)} < target := by
      have equation := wf.fix_eq (C := fun _ => Small) next i
      change chosen i = next i (fun j _ => chosen j) at equation
      unfold D
      rw [equation]
      exact (bad (past i (fun j _ => chosen j))).choose_spec
    have apart {i j : I} (h : i < j) : Disjoint (D j) (D i) :=
      (step j).1.mono_right fun _ hx => mem_iUnion.mpr ⟨⟨i, h⟩, hx⟩
    have disjoint : Pairwise fun i j => Disjoint (D i) (D j) := by
      intro i j ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact (apart lt).symm
      · exact apart gt
    exact noCover ⟨fun i => {x | Disjoint (f x) (D i)}, fun i => (step i).2,
      fun x => (omissions_card_le f D disjoint x).trans_lt (width x)⟩
  · intro every cover
    obtain ⟨S, small, misses⟩ := cover
    let f (x : V) := labels '' {i | x ∉ S i}
    have width (x : V) : #(f x) < χ := Cardinal.mk_image_le.trans_lt (misses x)
    obtain ⟨K, smallK, protects⟩ := every f width
    obtain ⟨i, outside⟩ : ∃ i, labels i ∉ K := by
      by_contra! inside
      let e (i : c.ord.ToType) : K := ⟨labels i, inside i⟩
      have injective : Function.Injective e := fun _ _ eq =>
        labels.injective (congrArg Subtype.val eq)
      exact smallK.not_ge (by simpa using Cardinal.mk_le_of_injective injective)
    have singleSmall : #({labels i} : Set W) < c := by
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans_le regular.aleph0_le
    have separated : Disjoint ({labels i} : Set W) K := Set.disjoint_singleton_left.mpr outside
    have eq : {x | Disjoint (f x) ({labels i} : Set W)} = S i := by
      ext x
      change Disjoint (f x) ({labels i} : Set W) ↔ x ∈ S i
      rw [Set.disjoint_singleton_right]
      constructor
      · intro notIn
        by_contra absent
        exact notIn ⟨i, absent, rfl⟩
      · rintro present ⟨j, absent, same⟩
        exact absent (labels.injective same ▸ present)
    exact (small i).not_ge (eq ▸ protects _ singleSmall separated)

end Erdos601.OmissionProtection

#print axioms Erdos601.OmissionProtection.omissions_card_le
#print axioms Erdos601.OmissionProtection.no_cover_iff_protection
