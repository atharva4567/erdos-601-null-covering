import Erdos601NullCovering
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Exponential

namespace Erdos601.CumulativeProtection

open Set Cardinal Ordinal Order
open scoped Cardinal Ordinal

universe u

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

def residualSet (f : V → Set V) (A D : Set V) : Set V :=
  {x ∈ A | ∀ y ∈ f x, y ∉ D}

def residual (f : V → Finset V) (A D : Set V) : Set V :=
  residualSet (fun x => (f x : Set V)) A D

/-- One fixed set `K` protects a target type against the entire small set of
exclusions. -/
def ProtectsSet (f : V → Set V) (c : Cardinal.{u}) (target : Ordinal.{u})
    (A K : Set V) : Prop :=
  ∀ D : Set V, #D < c → Disjoint D K → target ≤ inheritedType (residualSet f A D)

def Protects (f : V → Finset V) (c : Cardinal.{u}) (target : Ordinal.{u})
    (A K : Set V) : Prop :=
  ProtectsSet (fun x => (f x : Set V)) c target A K

/-- The indexed disjoint-petal conclusion needed at singular cardinals.
The same condition also follows from an ordinary delta system. -/
def PetalProperty (V : Type u) (c w : Cardinal.{u}) : Prop :=
  ∀ U : c.ord.ToType → Set V, (∀ j, #(U j) ≤ w) →
    ∃ (J : Set c.ord.ToType) (K : Set V), #J = c ∧ #K ≤ w ∧
      J.Pairwise (fun j k => Disjoint (U j \ K) (U k \ K))

private theorem separated_union_lower {J : Type u} [LinearOrder J] [WellFoundedLT J]
    (U : Set J) (β : Ordinal.{u}) (A : Set V) (B : J → Set V)
    (sub : ∀ j ∈ U, B j ⊆ A) (big : ∀ j ∈ U, β ≤ inheritedType (B j))
    (sep : ∀ j k, j < k → ∀ x ∈ B j, ∀ y ∈ B k, x < y) :
    β * (#U).ord ≤ inheritedType A := by
  classical
  have existsEmbedding (j : U) : Nonempty (((· < ·) : β.ToType → β.ToType → Prop) ↪r
      ((· < ·) : B j.val → B j.val → Prop)) := by
    apply Ordinal.type_le_iff'.mp
    rw [type_toType]
    exact big j.val j.property
  let e (j : U) := (existsEmbedding j).some
  let map : U × β.ToType → A := fun z =>
    ⟨(e z.1 z.2).val, sub z.1.val z.1.property (e z.1 z.2).property⟩
  have h : type (Prod.Lex (@LT.lt U _) (@LT.lt β.ToType _)) ≤ typeLT A := by
    apply (RelEmbedding.ofMonotone map ?_).ordinal_type_le
    intro x y hxy
    cases hxy with
    | @left j a k b hlt =>
      exact sep j.val k.val hlt _ (e j a).property _ (e k b).property
    | right j hlt => exact (e j).map_rel_iff.mpr hlt
  rw [type_prod_lex, type_toType] at h
  exact (mul_le_mul_right (Cardinal.ord_le_type ((· < ·) : U → U → Prop)) β).trans h

omit [LinearOrder V] [WellFoundedLT V] in
private theorem bad_card_le {J : Type u} (U : Set J) (K D : Set V) (B : J → Set V)
    (petals : U.Pairwise (fun j k => Disjoint (B j \ K) (B k \ K)))
    (avoid : Disjoint D K) : #({j ∈ U | ¬ Disjoint (B j) D} : Set J) ≤ #D := by
  classical
  let Bad : Set J := {j ∈ U | ¬ Disjoint (B j) D}
  have witness (j : Bad) : ∃ x : D, x.val ∈ B j.val \ K := by
    obtain ⟨x, hx, hd⟩ := Set.not_disjoint_iff.mp j.property.2
    exact ⟨⟨x, hd⟩, hx, fun hk => Set.disjoint_left.mp avoid hd hk⟩
  choose g hg using witness
  apply Cardinal.mk_le_of_injective (f := g)
  intro j k eq
  by_contra ne
  have distinct : j.val ≠ k.val := fun same => ne (Subtype.ext same)
  exact Set.disjoint_left.mp (petals j.property.1 k.property.1 distinct) (hg j)
    (by simpa only [eq] using hg k)

/-- A disjoint-petal property for bounded protectors gives cumulative
protection for every actual ordinal power with exponent of bounded size.
It permits arbitrary small unions of deletions because they are themselves
among the sets quantified over by `ProtectsSet`. -/
theorem protect_powers_width {c w : Cardinal.{u}} (infinite : ℵ₀ ≤ c) (width : ℵ₀ ≤ w)
    (petals : PetalProperty V c w) (f : V → Set V) (contactWidth : ∀ x, #(f x) ≤ w)
    {ξ : Ordinal.{u}} (smallExponent : ξ.card ≤ w) (A : Set V)
    (full : c.ord ^ ξ ≤ inheritedType A) :
    ∃ K : Set V, #K ≤ w ∧ ProtectsSet f c (c.ord ^ ξ) A K := by
  classical
  revert A
  induction ξ using Ordinal.lt_wf.induction with
  | h ξ ih =>
    intro A full
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit ξ with zero | ⟨η, rfl⟩ | limit
    · have hz : ξ = 0 := le_antisymm (zero (zero_le : (0 : Ordinal) ≤ ξ)) zero_le
      subst ξ
      rw [Ordinal.opow_zero] at full ⊢
      have nonempty : A.Nonempty := by
        have hA : typeLT A ≠ 0 := (zero_lt_one.trans_le full).ne'
        exact Set.nonempty_coe_sort.mp (Ordinal.type_ne_zero_iff_nonempty.mp hA)
      obtain ⟨x, hx⟩ := nonempty
      refine ⟨f x, contactWidth x, fun D _ hd => ?_⟩
      have hres : (residualSet f A D).Nonempty :=
        ⟨x, hx, fun y hy hD => Set.disjoint_left.mp hd hD hy⟩
      rw [Order.one_le_iff_ne_zero, inheritedType, type_ne_zero_iff_nonempty,
        Set.nonempty_coe_sort]
      exact hres
    · let β := c.ord ^ η
      let J := c.ord.ToType
      rw [Ordinal.opow_succ] at full ⊢
      have split : type (Prod.Lex (@LT.lt J _) (@LT.lt β.ToType _)) ≤ inheritedType A := by
        rw [type_prod_lex, type_toType, type_toType]
        exact full
      obtain ⟨e⟩ := Ordinal.type_le_iff'.mp split
      let B (j : J) : Set V := range (fun x : β.ToType => (e (j, x)).val)
      have Bsub (j : J) : B j ⊆ A := by
        rintro x ⟨a, rfl⟩
        exact (e (j, a)).property
      have Bbig (j : J) : β ≤ inheritedType (B j) := by
        rw [← Ordinal.type_toType β]
        let into (x : β.ToType) : B j := ⟨(e (j, x)).val, x, rfl⟩
        apply (RelEmbedding.ofMonotone into ?_).ordinal_type_le
        intro x y hxy
        exact e.map_rel_iff.mpr (Prod.Lex.right j hxy)
      have Bsep (j k : J) (less : j < k) : ∀ x ∈ B j, ∀ y ∈ B k, x < y := by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        exact e.map_rel_iff.mpr (Prod.Lex.left a b less)
      have prevSmall : η.card ≤ w := (Ordinal.card_le_card (Order.le_succ η)).trans smallExponent
      choose U smallU hProtected using fun j => ih η (Order.lt_succ η) prevSmall (B j) (Bbig j)
      obtain ⟨L, K, many, smallK, disjoint⟩ := petals U smallU
      refine ⟨K, smallK, fun D smallD avoid => ?_⟩
      let Good : Set J := {j ∈ L | Disjoint (U j) D}
      let Bad : Set J := {j ∈ L | ¬ Disjoint (U j) D}
      have badSmall : #Bad < c := (bad_card_le L K D U disjoint avoid).trans_lt smallD
      have goodCard : c ≤ #Good := by
        by_contra! hsmall
        have covers : Good ∪ Bad = L := by
          ext j
          simp only [Good, Bad, mem_union, mem_ofPred_eq]
          tauto
        have bound := (Cardinal.mk_union_le Good Bad).trans_lt
          (Cardinal.add_lt_of_lt infinite hsmall badSmall)
        rw [covers, many] at bound
        exact (lt_irrefl c) bound
      apply (mul_le_mul_right (Cardinal.ord_le_ord.mpr goodCard) β).trans
      refine separated_union_lower Good β _ (fun j => residualSet f (B j) D) ?_ ?_ ?_
      · intro j hj x hx
        exact ⟨Bsub j hx.1, hx.2⟩
      · intro j hj
        exact hProtected j D smallD hj.2.symm
      · intro j k hlt x hx y hy
        exact Bsep j k hlt x hx.1 y hy.1
    · have basePos : 0 < c.ord := by
        rw [pos_iff_ne_zero, ne_eq, ← Cardinal.ord_zero, Cardinal.ord_inj]
        exact (aleph0_pos.trans_le infinite).ne'
      have existsSubprotector (t : ξ.ToType) :
          ∃ K : Set V, #K ≤ w ∧ ProtectsSet f c (c.ord ^ (t : Ordinal)) A K := by
        have ht := t.toOrd.property
        apply ih (t : Ordinal) ht ((Ordinal.card_le_card ht.le).trans smallExponent) A
        exact (Ordinal.opow_le_opow_right basePos ht.le).trans full
      choose U smallU hProtected using existsSubprotector
      let K := ⋃ t, U t
      have Ksmall : #K ≤ w := by
        calc
          #K ≤ #ξ.ToType * ⨆ t : ξ.ToType, #(U t) := Cardinal.mk_iUnion_le _
          _ ≤ w * w := mul_le_mul' (by rwa [Cardinal.mk_toType])
            (ciSup_le' smallU)
          _ = w := Cardinal.mul_eq_self width
      refine ⟨K, Ksmall, fun D smallD avoid => ?_⟩
      apply (Ordinal.opow_le_of_isSuccLimit basePos.ne' limit).mpr
      intro t ht
      let j : ξ.ToType := Ordinal.ToType.mk ⟨t, ht⟩
      have hdis : Disjoint D (U j) := avoid.mono_right (subset_iUnion U j)
      have hj : (j : Ordinal) = t := congrArg Subtype.val
        (Ordinal.ToType.mk.symm_apply_apply (⟨t, ht⟩ : Set.Iio ξ))
      simpa only [hj] using hProtected j D smallD hdis

/-- Finite-contact specialization of cumulative protection for powers. -/
theorem protect_powers {c w : Cardinal.{u}} (infinite : ℵ₀ ≤ c) (width : ℵ₀ ≤ w)
    (petals : PetalProperty V c w) (f : V → Finset V)
    {ξ : Ordinal.{u}} (smallExponent : ξ.card ≤ w) (A : Set V)
    (full : c.ord ^ ξ ≤ inheritedType A) :
    ∃ K : Set V, #K ≤ w ∧ Protects f c (c.ord ^ ξ) A K := by
  apply protect_powers_width infinite width petals (fun x => (f x : Set V)) ?_ smallExponent A full
  intro x
  exact (Cardinal.le_aleph0_iff_set_countable.mpr (f x).finite_toSet.countable).trans width

end Erdos601.CumulativeProtection

#print axioms Erdos601.CumulativeProtection.protect_powers
#print axioms Erdos601.CumulativeProtection.protect_powers_width
