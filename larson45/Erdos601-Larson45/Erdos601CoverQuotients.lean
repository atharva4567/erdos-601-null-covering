import Erdos601CoverProjections
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Cover ideals and their actual Boolean-algebra quotients. -/
namespace Erdos601.CoverQuotients
open Set Ordinal Erdos601.Adaptive Erdos601.VertexCover Erdos601.CoverProjections
open scoped symmDiff
noncomputable section
variable {V I : Type} [LinearOrder V] [WellFoundedLT V] [LinearOrder I]

omit [LinearOrder I] in
def coneIdeal (p : V → List V) (X C : Set V) (top : inheritedType X ≤ threshold) :
    Ideal (AsBoolRing (Set C)) where
  carrier := {S | Null p X (Subtype.val '' ofBoolRing S)}
  zero_mem' := by
    change Null p X (Subtype.val '' ofBoolRing (0 : AsBoolRing (Set C)))
    rw [ofBoolRing_zero]
    have eq : X ∩ reach p (Subtype.val '' (⊥ : Set C)) = ∅ := by simp [reach, cone]
    unfold Null
    rw [eq]
    exact lt_of_le_of_ne ((type_mono (empty_subset X)).trans top) (small_ne countable_empty)
  add_mem' := by
    intro S T hS hT
    change Null p X (Subtype.val '' ofBoolRing (S + T))
    rw [ofBoolRing_add]
    apply null_mono p X _ (null_union p X _ _ top hS hT)
    rw [← image_union]
    exact image_mono symmDiff_subset_union
  smul_mem' := by
    intro S T hT
    change Null p X (Subtype.val '' ofBoolRing (S * T))
    rw [ofBoolRing_mul]
    exact null_mono p X (image_mono inter_subset_right) hT

omit [LinearOrder I] in
abbrev QRing (p : V → List V) (X C : Set V) (top : inheritedType X ≤ threshold) :=
  AsBoolRing (Set C) ⧸ coneIdeal p X C top

omit [LinearOrder I] in
instance quotientBooleanRing (p : V → List V) (X C : Set V)
    (top : inheritedType X ≤ threshold) : BooleanRing (QRing p X C top) where
  toRing := inferInstance
  isIdempotentElem a := by
    obtain ⟨S,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk _ S * Ideal.Quotient.mk _ S = Ideal.Quotient.mk _ S
    rw [← map_mul, BooleanRing.mul_self]

omit [LinearOrder I] in
abbrev CoverAlg (p : V → List V) (X C : Set V) (top : inheritedType X ≤ threshold) :=
  AsBoolAlg (QRing p X C top)

omit [LinearOrder I] in
structure Cover (p : V → List V) (Z X : Set V) where
  carrier : Set V
  marked : carrier ⊆ Z
  antichain : GraphIndependent (pathComparability p) carrier
  global : Global p X carrier

omit [LinearOrder I] in
theorem coneIdeal_proper (p : V → List V) (Z X : Set V)
    (hX : inheritedType X = threshold) (A : Cover p Z X) :
    (1 : AsBoolRing (Set A.carrier)) ∉ coneIdeal p X A.carrier hX.le := by
  classical
  intro h
  have hs : Null p X A.carrier := by
    change Null p X (Subtype.val '' ofBoolRing (1 : AsBoolRing (Set A.carrier))) at h
    have e : Subtype.val '' (⊤ : Set A.carrier) = A.carrier := by simp
    rwa [ofBoolRing_one,e] at h
  have e : (X ∩ reach p A.carrier) ∪ rest p X A.carrier = X := by
    ext x
    simp only [rest,mem_inter_iff,mem_union,mem_sdiff]
    tauto
  exact (full_union _ _ (e.symm ▸ hX : inheritedType
    ((X ∩ reach p A.carrier) ∪ rest p X A.carrier) = threshold)).elim hs.ne A.global.ne

omit [LinearOrder V] [WellFoundedLT V] [LinearOrder I] in
def pull (p : V → List V) (A C : Set V) (S : Set A) : Set C :=
  {c | ∃ a ∈ S, ancestor p A C c = some a}

omit [LinearOrder V] [WellFoundedLT V] [LinearOrder I] in
theorem image_pull (p : V → List V) (A C : Set V)
    (anti : GraphIndependent (pathComparability p) A) (S : Set A) :
    Subtype.val '' pull p A C S = pre p C (Subtype.val '' S) :=
  pre_image p A C anti S

omit [LinearOrder V] [WellFoundedLT V] [LinearOrder I] in
private theorem pull_mem_some (p : V → List V) (A C : Set V) {c : C} {a : A}
    (e : ancestor p A C c = some a) (S : Set A) :
    c ∈ pull p A C S ↔ a ∈ S := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact (Option.some.inj (e.symm.trans h)).symm ▸ hb
  · exact fun h ↦ ⟨a,h,e⟩

omit [LinearOrder V] [WellFoundedLT V] [LinearOrder I] in
private theorem pull_symmDiff (p : V → List V) (A C : Set V) (S T : Set A) :
    pull p A C (S ∆ T) = pull p A C S ∆ pull p A C T := by
  ext c
  cases e : ancestor p A C c with
  | none => simp [pull,e,Set.mem_symmDiff]
  | some a => simp only [pull_mem_some p A C e,Set.mem_symmDiff]

omit [LinearOrder V] [WellFoundedLT V] [LinearOrder I] in
private theorem pull_inter (p : V → List V) (A C : Set V) (S T : Set A) :
    pull p A C (S ∩ T) = pull p A C S ∩ pull p A C T := by
  ext c
  cases e : ancestor p A C c with
  | none => simp [pull,e]
  | some a => simp only [pull_mem_some p A C e,mem_inter_iff]

omit [LinearOrder V] [WellFoundedLT V] [LinearOrder I] in
private theorem image_pull_top_diff (p : V → List V) (A C : Set V)
    (anti : GraphIndependent (pathComparability p) A) :
    Subtype.val '' (pull p A C univ ∆ univ) = C \ reach p A := by
  ext x
  have key (c : C) : c ∈ pull p A C univ ↔ c.val ∈ reach p A := by
    constructor
    · rintro ⟨a,_,ha⟩
      exact mem_iUnion₂.mpr ⟨a.val,a.property,(ancestor_eq_some p A C anti c a).mp ha⟩
    · intro hc
      obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hc
      exact ⟨⟨a,ha⟩,mem_univ _, (ancestor_eq_some p A C anti c ⟨a,ha⟩).mpr h⟩
  simp only [mem_image,Set.mem_symmDiff,mem_univ,not_true_eq_false,and_false,false_or,
    true_and,mem_sdiff,key]
  exact ⟨by rintro ⟨c,hc,rfl⟩; exact ⟨c.property,hc⟩,
    by rintro ⟨hC,hn⟩; exact ⟨⟨x,hC⟩,hn,rfl⟩⟩

section Maps
variable (p : V → List V) (row : V → I) (Z X : Set V)
  (top : inheritedType X ≤ threshold) (orient : Oriented p row Z)
  (A C : Cover p Z X) (sep : Separated row A.carrier C.carrier)

def pullToQuotient : AsBoolRing (Set A.carrier) →+* QRing p X C.carrier top where
  toFun S := Ideal.Quotient.mk _ (toBoolRing (pull p A.carrier C.carrier (ofBoolRing S)))
  map_one' := by
    change Ideal.Quotient.mk _ (toBoolRing (pull p A.carrier C.carrier
      (ofBoolRing (1 : AsBoolRing (Set A.carrier))))) = 1
    rw [ofBoolRing_one, ← (Ideal.Quotient.mk (coneIdeal p X C.carrier top)).map_one,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    change Null p X (Subtype.val '' ofBoolRing
      (toBoolRing (pull p A.carrier C.carrier univ) - 1))
    rw [ofBoolRing_sub,ofBoolRing_toBoolRing,ofBoolRing_one]
    change Null p X (Subtype.val '' (pull p A.carrier C.carrier univ ∆ univ))
    rw [image_pull_top_diff p A.carrier C.carrier A.antichain]
    exact undefined_null p row Z X A.carrier C.carrier A.marked C.marked orient
      sep C.antichain A.global
  map_zero' := by
    change Ideal.Quotient.mk _ (toBoolRing (pull p A.carrier C.carrier
      (ofBoolRing (0 : AsBoolRing (Set A.carrier))))) = 0
    rw [ofBoolRing_zero]
    have h : pull p A.carrier C.carrier ∅ = ∅ := by ext c; simp [pull]
    rw [show (⊥ : Set A.carrier) = ∅ from rfl, h]
    exact (Ideal.Quotient.mk (coneIdeal p X C.carrier top)).map_zero
  map_add' S T := by
    change Ideal.Quotient.mk _ (toBoolRing (pull p A.carrier C.carrier (ofBoolRing (S+T)))) = _
    rw [ofBoolRing_add,pull_symmDiff,toBoolRing_symmDiff,map_add]
  map_mul' S T := by
    change Ideal.Quotient.mk _ (toBoolRing (pull p A.carrier C.carrier (ofBoolRing (S*T)))) = _
    rw [ofBoolRing_mul]
    change Ideal.Quotient.mk _ (toBoolRing (pull p A.carrier C.carrier
      (ofBoolRing S ∩ ofBoolRing T))) = _
    rw [pull_inter]
    rfl

theorem pull_zero_iff (S : AsBoolRing (Set A.carrier)) :
    pullToQuotient p row Z X top orient A C sep S = 0 ↔ S ∈ coneIdeal p X A.carrier top := by
  change Ideal.Quotient.mk (coneIdeal p X C.carrier top)
    (toBoolRing (pull p A.carrier C.carrier (ofBoolRing S))) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change Null p X (Subtype.val '' pull p A.carrier C.carrier (ofBoolRing S)) ↔
    Null p X (Subtype.val '' ofBoolRing S)
  rw [image_pull p A.carrier C.carrier A.antichain]
  exact null_pre_iff p row Z X _ C.carrier
    (fun _ h ↦ A.marked (by obtain ⟨a,_,rfl⟩ := h; exact a.property))
    C.marked orient (fun _ h ↦ sep _ (by obtain ⟨a,_,rfl⟩ := h; exact a.property))
    top C.global

def quotientRingMap : QRing p X A.carrier top →+* QRing p X C.carrier top :=
  Ideal.Quotient.lift _ (pullToQuotient p row Z X top orient A C sep)
    (fun S ↦ (pull_zero_iff p row Z X top orient A C sep S).mpr)

theorem quotientRingMap_mk (S : Set A.carrier) :
    quotientRingMap p row Z X top orient A C sep
        (Ideal.Quotient.mk _ (toBoolRing S)) =
      Ideal.Quotient.mk _ (toBoolRing (pull p A.carrier C.carrier S)) := by
  rw [quotientRingMap,Ideal.Quotient.lift_mk]
  rfl

/-- The induced unital Boolean homomorphism. Mathlib represents Boolean
homomorphisms by bounded lattice homomorphisms, which preserve complement. -/
def quotientMap : BoundedLatticeHom (CoverAlg p X A.carrier top) (CoverAlg p X C.carrier top) :=
  (quotientRingMap p row Z X top orient A C sep).asBoolAlg

theorem quotientMap_injective : Function.Injective (quotientMap p row Z X top orient A C sep) := by
  have h := fun S ↦ (pull_zero_iff p row Z X top orient A C sep S).mpr
  have inj : Function.Injective (quotientRingMap p row Z X top orient A C sep) :=
    RingHom.lift_injective_of_ker_le_ideal _ h (fun _ hz ↦
      (pull_zero_iff p row Z X top orient A C sep _).mp (RingHom.mem_ker.mp hz))
  exact toBoolAlg.injective.comp (inj.comp ofBoolAlg.injective)

theorem quotientMap_complement (a : CoverAlg p X A.carrier top) :
    quotientMap p row Z X top orient A C sep aᶜ =
      (quotientMap p row Z X top orient A C sep a)ᶜ :=
  map_compl' _ _

end Maps

theorem quotientRingMap_comp (p : V → List V) (row : V → I) (Z X : Set V)
    (top : inheritedType X ≤ threshold) (orient : Oriented p row Z)
    (A C D : Cover p Z X)
    (sepAC : Separated row A.carrier C.carrier)
    (sepCD : Separated row C.carrier D.carrier)
    (sepAD : Separated row A.carrier D.carrier) :
    (quotientRingMap p row Z X top orient C D sepCD).comp
        (quotientRingMap p row Z X top orient A C sepAC) =
      quotientRingMap p row Z X top orient A D sepAD := by
  apply RingHom.ext
  intro x
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, show s = toBoolRing (ofBoolRing s) by simp,
    quotientRingMap_mk, quotientRingMap_mk, quotientRingMap_mk,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change Null p X (Subtype.val '' ofBoolRing
    (toBoolRing (pull p C.carrier D.carrier (pull p A.carrier C.carrier (ofBoolRing s))) -
      toBoolRing (pull p A.carrier D.carrier (ofBoolRing s))))
  rw [ofBoolRing_sub, ofBoolRing_toBoolRing, ofBoolRing_toBoolRing,
    image_symmDiff Subtype.val_injective,
    image_pull p C.carrier D.carrier C.antichain,
    image_pull p A.carrier C.carrier A.antichain,
    image_pull p A.carrier D.carrier A.antichain]
  let S : Set V := Subtype.val '' ofBoolRing s
  have sub : S ⊆ A.carrier := by rintro _ ⟨a,_,rfl⟩; exact a.property
  apply null_mono p X _ (composition_null p row Z X S C.carrier D.carrier
    (sub.trans A.marked) C.marked D.marked orient (fun _ h ↦ sepAC _ (sub h))
    sepCD D.antichain C.global)
  rw [pre_comp_exact p row Z S C.carrier D.carrier (sub.trans A.marked) C.marked orient
    (fun _ h ↦ sepAC _ (sub h))]
  intro v hv
  rcases Set.mem_symmDiff.mp hv with h | h
  · exact (h.2 h.1.1).elim
  · exact ⟨h.1,h.2⟩

theorem quotientMap_comp (p : V → List V) (row : V → I) (Z X : Set V)
    (top : inheritedType X ≤ threshold) (orient : Oriented p row Z)
    (A C D : Cover p Z X)
    (sepAC : Separated row A.carrier C.carrier)
    (sepCD : Separated row C.carrier D.carrier)
    (sepAD : Separated row A.carrier D.carrier) :
    (quotientMap p row Z X top orient C D sepCD).comp
        (quotientMap p row Z X top orient A C sepAC) =
      quotientMap p row Z X top orient A D sepAD := by
  apply BoundedLatticeHom.ext
  intro x
  exact congrArg (fun (f : QRing p X A.carrier top →+* QRing p X D.carrier top) ↦
    toBoolAlg (f (ofBoolAlg x)))
    (quotientRingMap_comp p row Z X top orient A C D sepAC sepCD sepAD)

omit [LinearOrder I] in
theorem exists_separated_covers {p : V → List V} {row : V → Index} {Z X : Set V}
    (late : ∀ b : Index, ∃ C : Cover p Z X, C.carrier.Countable ∧
      ∀ v ∈ C.carrier, b < row v) :
    ∃ C : Index → Cover p Z X, (∀ i, (C i).carrier.Countable) ∧
      ∀ i j, i < j → Separated row (C i).carrier (C j).carrier := by
  classical
  let F := {C : Cover p Z X // C.carrier.Countable}
  have step (i : Index) (prev : ∀ j : Index, j < i → F) :
      ∃ C : F, ∀ j (lt : j < i), Separated row (prev j lt).val.carrier C.val.carrier := by
    let _ := (past_countable i).to_subtype
    let U : Set Index := ⋃ j : Iio i, row '' (prev j.val j.property).val.carrier
    have small : U.Countable := countable_iUnion (fun j ↦ (prev j.val j.property).property.image _)
    have hinit (a : Index) : (Iic a).Countable := by
      exact ((past_countable a).insert a).mono (fun x h ↦ h.eq_or_lt.imp_right id)
    have not_cover : ¬ (univ : Set Index) ⊆ ⋃ a ∈ U, Iic a :=
      fun h ↦ index_uncountable ((small.biUnion (fun a _ ↦ hinit a)).mono h)
    obtain ⟨b,_,nb⟩ := Set.not_subset.mp not_cover
    obtain ⟨C,hC,hLate⟩ := late b
    refine ⟨⟨C,hC⟩,fun j lt v hv w hw ↦ ?_⟩
    have uv : row v ∈ U := mem_iUnion.mpr ⟨⟨j,lt⟩,v,hv,rfl⟩
    have low : row v < b := lt_of_not_ge (fun h ↦ nb (mem_iUnion₂.mpr ⟨row v,uv,h⟩))
    exact low.trans (hLate w hw)
  let f := wellFounded_lt.fix (C := fun _ : Index ↦ F) (fun i prev ↦ (step i prev).choose)
  refine ⟨fun i ↦ (f i).val,fun i ↦ (f i).property,fun i j h ↦ ?_⟩
  change Separated row (f i).val.carrier (f j).val.carrier
  have eq : f j = (step j (fun i _ ↦ f i)).choose := WellFounded.fix_eq _ _ _
  rw [eq]
  exact (step j (fun i _ ↦ f i)).choose_spec i h

end
end Erdos601.CoverQuotients
#print axioms Erdos601.CoverQuotients.coneIdeal_proper
#print axioms Erdos601.CoverQuotients.quotientRingMap_mk
#print axioms Erdos601.CoverQuotients.quotientMap_injective
#print axioms Erdos601.CoverQuotients.quotientMap_complement
#print axioms Erdos601.CoverQuotients.quotientMap_comp
#print axioms Erdos601.CoverQuotients.exists_separated_covers
