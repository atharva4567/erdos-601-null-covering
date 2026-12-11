import Erdos601Graph
import Erdos601OmissionProtection
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.Hom.Lex

namespace Erdos601.ParallelAntichains

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

/-- Up to κ pools of size at least κ have disjoint allocations of size κ.
The allocation uses one point at a time, so κ can be singular. -/
private theorem allocate {I V : Type u} {κ : Cardinal.{u}} (infinite : ℵ₀ ≤ κ)
    (capacity : #I ≤ κ) (pool : I → Set V) (large : ∀ i, κ ≤ #(pool i)) :
    ∃ P : I → Set V, (∀ i, P i ⊆ pool i ∧ κ ≤ #(P i)) ∧
      Pairwise (fun i i' => Disjoint (P i) (P i')) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr nonempty =>
    let K := κ.ord.ToType
    have hK : #K = κ := Cardinal.mk_ord_toType κ
    have hCard : #(I × K) = #K := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id, hK]
      exact Cardinal.mul_eq_right infinite capacity (Cardinal.mk_ne_zero I)
    let schedule : K ≃ I × K := (Cardinal.eq.mp hCard.symm).some
    have fewEarlier (t : K) : #(Iio t : Set K) < κ := by
      have ordEq : (Cardinal.mk K).ord = typeLT K := by rw [hK, Ordinal.type_toType]
      simpa only [hK] using Cardinal.mk_Iio_lt t ordEq
    have fresh (t : K) (old : ∀ s : K, s < t → V) :
        ∃ v ∈ pool (schedule t).1, v ∉ range (fun s : Iio t => old s.val s.property) := by
      by_contra! none
      exact ((Cardinal.mk_le_mk_of_subset none).trans_lt
        (Cardinal.mk_range_le.trans_lt (fewEarlier t))).not_ge (large (schedule t).1)
    let wf : WellFounded ((· < ·) : K → K → Prop) := wellFounded_lt
    let next (t : K) (old : ∀ s : K, s < t → V) := (fresh t old).choose
    let chosen : K → V := wf.fix (C := fun _ => V) next
    have step (t : K) : chosen t ∈ pool (schedule t).1 ∧
        chosen t ∉ range (fun s : Iio t => chosen s.val) := by
      have eq := wf.fix_eq (C := fun _ => V) next t
      change chosen t = next t (fun s _ => chosen s) at eq
      have prop := (fresh t (fun s _ => chosen s)).choose_spec
      change next t (fun s _ => chosen s) ∈ pool (schedule t).1 ∧
        next t (fun s _ => chosen s) ∉ range (fun s : Iio t => chosen s.val) at prop
      rwa [← eq] at prop
    have distinct : Function.Injective chosen := by
      intro s t h
      rcases lt_trichotomy s t with lt | eq | gt
      · exact False.elim ((step t).2 ⟨⟨s, lt⟩, h⟩)
      · exact eq
      · exact False.elim ((step s).2 ⟨⟨t, gt⟩, h.symm⟩)
    let pick (i : I) (t : K) := chosen (schedule.symm (i, t))
    refine ⟨fun i => range (pick i), ?_, ?_⟩
    · intro i
      constructor
      · rintro v ⟨t, rfl⟩
        simpa [pick] using (step (schedule.symm (i, t))).1
      · rw [Cardinal.mk_range_eq _ (fun a b eq =>
          congrArg Prod.snd (schedule.symm.injective (distinct eq))), hK]
    · intro i i' ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨s, rfl⟩ ⟨t, same⟩
      exact ne (congrArg Prod.fst (schedule.symm.injective (distinct same.symm)))

private theorem allocateEligible {I V : Type u} {κ : Cardinal.{u}} (infinite : ℵ₀ ≤ κ)
    (capacity : #I ≤ κ) (pool : I → Set V) :
    ∃ P : I → Set V, (∀ i, P i ⊆ pool i ∧ (κ ≤ #(pool i) → κ ≤ #(P i))) ∧
      Pairwise (fun i i' => Disjoint (P i) (P i')) := by
  classical
  let Good := {i : I // κ ≤ #(pool i)}
  obtain ⟨Q, large, apart⟩ := allocate infinite ((Cardinal.mk_subtype_le _).trans capacity)
    (fun i : Good => pool i.val) (fun i => i.property)
  let P (i : I) := if h : κ ≤ #(pool i) then Q ⟨i, h⟩ else ∅
  refine ⟨P, ?_, ?_⟩
  · intro i
    by_cases h : κ ≤ #(pool i)
    · simpa only [P, dif_pos h] using
        (show Q ⟨i, h⟩ ⊆ pool i ∧ (κ ≤ #(pool i) → κ ≤ #(Q ⟨i, h⟩)) from
          ⟨(large ⟨i, h⟩).1, fun _ => (large ⟨i, h⟩).2⟩)
    · simp [P, h]
  · intro i i' ne
    by_cases h : κ ≤ #(pool i) <;> by_cases h' : κ ≤ #(pool i') <;> simp [P, h, h']
    exact apart (fun eq => ne (congrArg Subtype.val eq))

private theorem small_iUnion {I V : Type u} {κ : Cardinal.{u}}
    (infinite : ℵ₀ ≤ κ) (few : #I < κ.ord.cof)
    (A : I → Set V) (small : ∀ i, #(A i) < κ) : #(⋃ i, A i) < κ :=
  (Cardinal.mk_iUnion_le A).trans_lt
    (Cardinal.mul_lt_of_lt infinite (few.trans_le (Ordinal.cof_ord_le κ))
      (Cardinal.iSup_lt_of_lt_cof_ord few small))

variable {I J : Type u} {κ : Cardinal.{u}}

private abbrev Block (κ : Cardinal.{u}) := κ.ord.ToType

/-- Parallel free sets for a dependency relation with a natural-number
level function and finitely many predecessors per vertex. -/
theorem parallel_free_sets (cof : ℵ₀ < κ.ord.cof) (capacity : #I ≤ κ)
    (ancestor : (J ×ₗ Block κ) → (J ×ₗ Block κ) → Prop)
    (depth : J ×ₗ Block κ → ℕ)
    (deeper : ∀ ⦃x y⦄, ancestor x y → depth x < depth y)
    (finite : ∀ y, {x | ancestor x y}.Finite) :
    ∃ A : I → Set (J ×ₗ Block κ),
      (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ¬ ancestor x y) ∧
      Pairwise (fun i i' => Disjoint (A i) (A i')) ∧
      ∀ j : J, {i | #( {x : Block κ | toLex (j, x) ∈ A i} : Set (Block κ)) < κ}.Finite := by
  classical
  have infinite : ℵ₀ ≤ κ := cof.le.trans (Ordinal.cof_ord_le κ)
  let Layer := I → J → Set (Block κ)
  let W (j : J) (n : ℕ) : Set (Block κ) := {x | depth (toLex (j, x)) = n}
  let pool (n : ℕ) (old : ∀ m : ℕ, m < n → Layer) (i : I) (j : J) : Set (Block κ) :=
    {x ∈ W j n | ∀ m (hm : m < n) j' (y : Block κ), y ∈ old m hm i j' →
      ¬ ancestor (toLex (j', y)) (toLex (j, x))}
  let alloc (n : ℕ) (old : ∀ m : ℕ, m < n → Layer) (j : J) :=
    allocateEligible infinite capacity (fun i => pool n old i j)
  let next (n : ℕ) (old : ∀ m : ℕ, m < n → Layer) : Layer :=
    fun i j => (alloc n old j).choose i
  let wf : WellFounded ((· < ·) : ℕ → ℕ → Prop) := wellFounded_lt
  let P : ℕ → Layer := wf.fix (C := fun _ => Layer) next
  let R (n : ℕ) : Layer := pool n (fun m _ => P m)
  have step (n : ℕ) (j : J) :
      (∀ i, P n i j ⊆ R n i j ∧ (κ ≤ #(R n i j) → κ ≤ #(P n i j))) ∧
      Pairwise (fun i i' => Disjoint (P n i j) (P n i' j)) := by
    have eq := wf.fix_eq (C := fun _ => Layer) next n
    change P n = next n (fun m _ => P m) at eq
    rw [eq]
    exact (alloc n (fun m _ => P m) j).choose_spec
  let A (i : I) : Set (J ×ₗ Block κ) :=
    {x | ∃ n, (ofLex x).2 ∈ P n i (ofLex x).1}
  have leDepth (n : ℕ) (i : I) (j : J) {x : Block κ} (hx : x ∈ P n i j) :
      depth (toLex (j, x)) = n := ((step n j).1 i).1 hx |>.1
  have free : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ¬ ancestor x y := by
    rintro i x ⟨n, hx⟩ y ⟨m, hy⟩ edge
    have xn : depth x = n := leDepth n i (ofLex x).1 hx
    have ym : depth y = m := leDepth m i (ofLex y).1 hy
    have hnm : n < m := by simpa only [xn, ym] using deeper edge
    exact (((step m (ofLex y).1).1 i).1 hy).2 n hnm (ofLex x).1 (ofLex x).2 hx edge
  have apart : Pairwise (fun i i' => Disjoint (A i) (A i')) := by
    intro i i' ne
    apply Set.disjoint_left.mpr
    rintro x ⟨n, hx⟩ ⟨m, hy⟩
    have eq := (leDepth n i (ofLex x).1 hx).symm.trans (leDepth m i' (ofLex x).1 hy)
    exact Set.disjoint_left.mp ((step n (ofLex x).1).2 ne) hx (eq.symm ▸ hy)
  refine ⟨A, free, apart, ?_⟩
  intro j
  let predecessors (y : J ×ₗ Block κ) := (finite y).toFinset
  let stratum (n k : ℕ) : Set (Block κ) :=
    {x ∈ W j n | (predecessors (toLex (j, x))).card = k}
  have heavy : ∃ n k, κ ≤ #(stratum n k) := by
    by_contra! light
    have small := small_iUnion infinite
      (I := ULift.{u} (ℕ × ℕ)) (by simpa using cof)
      (fun q => stratum q.down.1 q.down.2) (fun q => light q.down.1 q.down.2)
    have all : (⋃ q : ULift.{u} (ℕ × ℕ), stratum q.down.1 q.down.2) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact mem_iUnion.mpr ⟨ULift.up (depth (toLex (j, x)),
        (predecessors (toLex (j, x))).card), rfl, rfl⟩
    have impossible : κ < κ := by
      simpa only [all, Cardinal.mk_univ, Cardinal.mk_ord_toType] using small
    exact impossible.false
  obtain ⟨n, k, heavy⟩ := heavy
  have finiteBad : {i | #({x : Block κ | toLex (j, x) ∈ A i} : Set (Block κ)) < κ}.Finite := by
    let Bad : Set I := {i | #({x : Block κ | toLex (j, x) ∈ A i} : Set (Block κ)) < κ}
    change Bad.Finite
    by_contra notFinite
    have hInf : Bad.Infinite := notFinite
    let e (a : Fin (k + 1)) : Bad := hInf.natEmbedding Bad a.val
    have inj : Function.Injective e := fun _ _ eq => Fin.ext ((hInf.natEmbedding Bad).injective eq)
    have light (a : ULift.{u} (Fin (k + 1))) : #(R n (e a.down).val j) < κ := by
      apply lt_of_not_ge
      intro large
      have sub : P n (e a.down).val j ⊆ {x : Block κ | toLex (j, x) ∈ A (e a.down).val} :=
        fun _ hx => ⟨n, hx⟩
      exact (e a.down).property.not_ge
        ((((step n j).1 (e a.down).val).2 large).trans (Cardinal.mk_le_mk_of_subset sub))
    have contains : stratum n k ⊆ ⋃ a : ULift.{u} (Fin (k + 1)), R n (e a.down).val j := by
      intro x hx
      by_contra miss
      have killed (a : Fin (k + 1)) : ∃ (m : ℕ) (_ : m < n) (j' : J) (y : Block κ),
          y ∈ P m (e a).val j' ∧ ancestor (toLex (j', y)) (toLex (j, x)) := by
        have bad : x ∉ R n (e a).val j := fun h => miss (mem_iUnion.mpr ⟨ULift.up a, h⟩)
        change ¬ (x ∈ W j n ∧ _) at bad
        simpa only [hx.1, true_and, not_forall, Classical.not_imp, Classical.not_not,
          exists_prop] using bad
      choose m _ j' y hy using killed
      let pick (a : Fin (k + 1)) : ↥(predecessors (toLex (j, x))) :=
        ⟨toLex (j' a, y a), (finite _).mem_toFinset.mpr (hy a).2⟩
      have different : Function.Injective pick := by
        intro a b same
        have verticesEq := congrArg Subtype.val same
        by_contra ne
        have first : (pick a).val ∈ A (e a).val := ⟨m a, (hy a).1⟩
        have second : (pick b).val ∈ A (e b).val := ⟨m b, (hy b).1⟩
        exact Set.disjoint_left.mp (apart (fun eq => ne (inj (Subtype.ext eq))))
          first (verticesEq.symm ▸ second)
      have impossible := Fintype.card_le_of_injective pick different
      simp only [Fintype.card_fin, Fintype.card_coe, hx.2] at impossible
      omega
    have few : #(ULift.{u} (Fin (k + 1))) < κ.ord.cof := by
      simpa using (Cardinal.natCast_lt_aleph0 (n := k + 1)).trans cof
    exact heavy.not_gt
      ((Cardinal.mk_le_mk_of_subset contains).trans_lt (small_iUnion infinite few _ light))
  exact finiteBad

private theorem finite_predecessors_of_depth {X : Type*} (ancestor : X → X → Prop)
    (depth : X → ℕ) (deeper : ∀ ⦃x y⦄, ancestor x y → depth x < depth y)
    (unique : ∀ ⦃x y z⦄, ancestor x z → ancestor y z → depth x = depth y → x = y)
    (y : X) : {x | ancestor x y}.Finite := by
  apply Set.Finite.of_finite_image (f := depth)
  · exact (finite_Iio (depth y)).subset (by rintro _ ⟨x, hx, rfl⟩; exact deeper hx)
  · intro a ha b hb same
    exact unique ha hb same

/-- On equal blocks of initial order type κ, the successful block-index
sets of a disjoint family of antichains form a cofinite cover. -/
theorem parallel_antichains (cof : ℵ₀ < κ.ord.cof) (capacity : #I ≤ κ)
    (ancestor : (J ×ₗ Block κ) → (J ×ₗ Block κ) → Prop)
    (depth : J ×ₗ Block κ → ℕ)
    (deeper : ∀ ⦃x y⦄, ancestor x y → depth x < depth y)
    (unique : ∀ ⦃x y z⦄, ancestor x z → ancestor y z → depth x = depth y → x = y) :
    ∃ A : I → Set (J ×ₗ Block κ),
      (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ¬ ancestor x y) ∧
      Pairwise (fun i i' => Disjoint (A i) (A i')) ∧
      ∀ j : J, {i | #( {x : Block κ | toLex (j, x) ∈ A i} : Set (Block κ)) < κ}.Finite := by
  exact parallel_free_sets cof capacity ancestor depth deeper
    (finite_predecessors_of_depth ancestor depth deeper unique)

section OrdinalProduct

variable [LinearOrder J] [WellFoundedLT J]

private theorem type_block_product :
    typeLT (J ×ₗ Block κ) = κ.ord * typeLT J := by
  change Ordinal.type (Prod.Lex ((· < ·) : J → J → Prop)
    ((· < ·) : Block κ → Block κ → Prop)) = _
  rw [Ordinal.type_prod_lex, Ordinal.type_toType]

private theorem type_le_of_large_sections (A : Set (J ×ₗ Block κ)) :
    κ.ord * inheritedType {j : J | κ ≤ #({x : Block κ | toLex (j, x) ∈ A} : Set (Block κ))}
      ≤ inheritedType A := by
  classical
  let Good : Set J := {j | κ ≤ #({x : Block κ | toLex (j, x) ∈ A} : Set (Block κ))}
  let sectionAt (j : J) : Set (Block κ) := {x | toLex (j, x) ∈ A}
  have each (j : Good) : Nonempty (((· < ·) : Block κ → Block κ → Prop) ↪r
      ((· < ·) : sectionAt j.val → sectionAt j.val → Prop)) := by
    apply Ordinal.type_le_iff'.mp
    rw [Ordinal.type_toType, Cardinal.ord_le, Ordinal.card_type]
    exact j.property
  let e (j : Good) := (each j).some
  let f (a : Good ×ₗ Block κ) : A :=
    ⟨toLex ((ofLex a).1.val, (e (ofLex a).1 (ofLex a).2).val),
      (e (ofLex a).1 (ofLex a).2).property⟩
  change κ.ord * typeLT Good ≤ _
  rw [← type_block_product]
  apply (OrderEmbedding.ofStrictMono f ?_).ltEmbedding.ordinal_type_le
  intro a b hab
  change f a < f b
  rcases Prod.Lex.lt_iff.mp hab with h | ⟨h, h'⟩
  · exact Prod.Lex.lt_iff.mpr (Or.inl h)
  · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg Subtype.val h, ?_⟩)
    change (e (ofLex a).1 (ofLex a).2).val < (e (ofLex b).1 (ofLex b).2).val
    rw [h]
    exact (e (ofLex b).1).map_rel_iff.mpr h'

/-- The no-cover hypothesis gives a full free set for finite-predecessor
dependencies with a natural-number level function. -/
theorem ordinal_free_of_no_cover (cof : ℵ₀ < κ.ord.cof) (capacity : #I ≤ κ)
    (β : Ordinal.{u}) (noCover : ¬ OmissionProtection.HasCover (V := β.ToType) I ℵ₀ β)
    (ancestor : (β.ToType ×ₗ Block κ) → (β.ToType ×ₗ Block κ) → Prop)
    (depth : (β.ToType ×ₗ Block κ) → ℕ)
    (deeper : ∀ ⦃x y⦄, ancestor x y → depth x < depth y)
    (finite : ∀ y, {x | ancestor x y}.Finite) :
    ∃ A : Set (β.ToType ×ₗ Block κ),
      (∀ x ∈ A, ∀ y ∈ A, ¬ ancestor x y) ∧ κ.ord * β ≤ inheritedType A := by
  obtain ⟨A, free, _, finiteBad⟩ := parallel_free_sets cof capacity ancestor depth deeper finite
  let Good (i : I) : Set β.ToType := {j | κ ≤ #({x : Block κ | toLex (j, x) ∈ A i} : Set (Block κ))}
  have existsGood : ∃ i, β ≤ inheritedType (Good i) := by
    by_contra! allSmall
    apply noCover
    refine ⟨Good, allSmall, fun j => Cardinal.lt_aleph0_iff_set_finite.mpr ?_⟩
    simpa only [Good, Set.mem_ofPred_eq, not_le] using finiteBad j
  obtain ⟨i, fullGood⟩ := existsGood
  exact ⟨A i, free i, (mul_le_mul_right fullGood _).trans (type_le_of_large_sections (A i))⟩

/-- A cofinite cover produces a finite set mapping with no full free set.
Distinct vertices get distinct labels chosen from the members covering
their own block. This ensures the set mapping never names its own argument. -/
theorem bad_finite_map_of_cover (infinite : ℵ₀ ≤ κ) (β : Ordinal.{u})
    (size : #(β.ToType ×ₗ Block κ) ≤ κ)
    (cover : OmissionProtection.HasCover (V := β.ToType) (Block κ) ℵ₀ β) :
    ∃ f : (β.ToType ×ₗ Block κ) → Finset (β.ToType ×ₗ Block κ),
      (∀ x, x ∉ f x) ∧
      ∀ A : Set (β.ToType ×ₗ Block κ), (∀ x ∈ A, ∀ y ∈ A, y ∉ f x) →
        inheritedType A < κ.ord * β := by
  classical
  obtain ⟨pieces, small, omits⟩ := cover
  let X := β.ToType ×ₗ Block κ
  let pool (x : X) : Set (Block κ) := {i | (ofLex x).1 ∈ pieces i}
  have mkK : #(Block κ) = κ := Cardinal.mk_ord_toType κ
  have basePos : 0 < κ.ord := Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le infinite)
  let _ : Infinite (Block κ) := Cardinal.infinite_iff.mpr (mkK.symm ▸ infinite)
  have big (x : X) : κ ≤ #(pool x) := by
    have missing : #( (pool x)ᶜ : Set (Block κ)) < #(Block κ) :=
      (omits (ofLex x).1).trans_le (mkK.symm ▸ infinite)
    have eq := Cardinal.mk_compl_of_infinite _ missing
    rw [compl_compl, mkK] at eq
    exact eq.ge
  obtain ⟨Q, avail, apart⟩ := allocate infinite size pool big
  have nonempty (x : X) : (Q x).Nonempty := Cardinal.mk_set_ne_zero_iff.mp
    ((Cardinal.aleph0_pos.trans_le infinite).trans_le (avail x).2).ne'
  choose tag choice using nonempty
  have tag_inj : Function.Injective tag := by
    intro x y eq
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (choice x) (eq.symm ▸ choice y)
  let hits (x : X) : Set X := {y | (ofLex x).1 ∉ pieces (tag y)}
  have fin (x : X) : (hits x).Finite :=
    (Cardinal.lt_aleph0_iff_set_finite.mp (omits (ofLex x).1)).preimage tag_inj.injOn
  let f (x : X) : Finset X := (fin x).toFinset
  refine ⟨f, fun x h => (fin x).mem_toFinset.mp h ((avail x).1 (choice x)), ?_⟩
  intro A free
  by_cases empty : A = ∅
  · subst A
    have positive : 0 < β :=
      zero_le.trans_lt (small (Classical.choice (inferInstance : Nonempty (Block κ))))
    rw [show inheritedType (∅ : Set X) = 0 from Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance]
    simpa only [mul_zero] using mul_lt_mul_of_pos_left positive basePos
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let G := pieces (tag a)
  have lies (x : A) : (ofLex x.val).1 ∈ G := by
    by_contra missing
    exact free x.val x.property a ha ((fin x.val).mem_toFinset.mpr missing)
  let e (x : A) : G ×ₗ Block κ := toLex (⟨(ofLex x.val).1, lies x⟩, (ofLex x.val).2)
  have strict : StrictMono e := by
    intro x y h
    change x.val < y.val at h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨eq, h⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl h)
    · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨Subtype.ext eq, h⟩)
  have le := (OrderEmbedding.ofStrictMono e strict).ltEmbedding.ordinal_type_le
  rw [type_block_product] at le
  exact le.trans_lt (mul_lt_mul_of_pos_left (small (tag a)) basePos)

/-- A rayless ordinal graph on κ·β has a full independent set if its
β-indexed blocks admit no smaller-piece cofinite cover at an arity
at most κ. The graph conclusion uses the development's actual
ray and inherited-order definitions. -/
theorem ordinal_partition_of_no_cover (cof : ℵ₀ < κ.ord.cof) (capacity : #I ≤ κ)
    (β : Ordinal.{u})
    (noCover : ¬ OmissionProtection.HasCover (V := β.ToType) I ℵ₀ β) :
    Partition (κ.ord * β) := by
  classical
  let X := β.ToType ×ₗ Block κ
  have orderType : typeLT X = κ.ord * β :=
    type_block_product.trans (by rw [Ordinal.type_toType])
  have iso : Nonempty (X ≃o (κ.ord * β).ToType) := by
    rw [← Ordinal.type_toType (κ.ord * β)] at orderType
    exact (Ordinal.type_eq.mp orderType).map OrderIso.ofRelIsoLT
  let φ := iso.some
  intro G rayless
  let H : SimpleGraph X := G.comap φ
  have raylessH : Rayless H := by
    rintro ⟨f, inj, edges⟩
    exact rayless ⟨φ ∘ f, φ.injective.comp inj, edges⟩
  obtain ⟨_, p, _, paths, edges, _⟩ := exists_normal_rayless_comparability raylessH
  have injPath : Function.Injective p := by
    intro x y same
    exact Option.some.inj ((paths x).2.symm.trans (same ▸ (paths y).2))
  let ancestor := PathAncestor p
  let depth (x : X) := (p x).length
  have deeper ⦃x y⦄ (h : ancestor x y) : depth x < depth y := by
    apply lt_of_le_of_ne h.1.length_le
    exact fun eq => h.2 (injPath (h.1.eq_of_length eq))
  have unique ⦃x y z⦄ (hx : ancestor x z) (hy : ancestor y z) (eq : depth x = depth y) :
      x = y := by
    apply injPath
    change (p x).length = (p y).length at eq
    rw [List.prefix_iff_eq_take.mp hx.1, List.prefix_iff_eq_take.mp hy.1, eq]
  have finite (y : X) : {x | ancestor x y}.Finite := by
    apply Set.Finite.of_finite_image (f := depth)
    · exact (finite_Iio (depth y)).subset (by rintro _ ⟨x, hx, rfl⟩; exact deeper hx)
    · intro a ha b hb same
      exact unique ha hb same
  obtain ⟨A, independent, typeA⟩ := ordinal_free_of_no_cover cof capacity β noCover
    ancestor depth deeper finite
  let B := φ '' A
  let embedding : A → B := fun x => ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩
  have strict : StrictMono embedding := fun _ _ h => φ.strictMono h
  have fullB : inheritedType B = κ.ord * β := by
    apply le_antisymm
    · exact (OrderEmbedding.subtype (· ∈ B)).ltEmbedding.ordinal_type_le.trans
        (Ordinal.type_toType (κ.ord * β)).le
    · exact typeA.trans (OrderEmbedding.ofStrictMono embedding strict).ltEmbedding.ordinal_type_le
  refine ⟨B, ?_, fullB⟩
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ conflict
  rcases edges conflict with pre | pre
  · exact independent x hx y hy pre
  · exact independent y hy x hx pre

end OrdinalProduct

end Erdos601.ParallelAntichains

#print axioms Erdos601.ParallelAntichains.parallel_antichains
#print axioms Erdos601.ParallelAntichains.parallel_free_sets
#print axioms Erdos601.ParallelAntichains.ordinal_free_of_no_cover
#print axioms Erdos601.ParallelAntichains.bad_finite_map_of_cover
#print axioms Erdos601.ParallelAntichains.ordinal_partition_of_no_cover
