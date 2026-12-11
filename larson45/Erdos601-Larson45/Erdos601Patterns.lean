import Erdos601CohenRows
import Erdos601Adaptive

/-! Exact finite ancestor classes in a row of type ω₁^(ω+1).
All order types are inherited. No forcing or guessing assumptions. -/
namespace Erdos601.Patterns
open Set Ordinal Order Erdos601.CohenRows Erdos601.Adaptive
open scoped Ordinal Cardinal

noncomputable section
abbrev K : Ordinal.{0} := ω₁
abbrev T : Ordinal.{0} := K ^ (ω : Ordinal)
abbrev S : Ordinal.{0} := T * K
variable {V : Type} [LinearOrder V] [WellFoundedLT V]

private theorem k1 : 1 < K := one_lt_omega0.trans omega0_lt_omega_one
private theorem kp : 0 < K := zero_lt_one.trans k1
private theorem tp : 0 < T := opow_pos _ kp
private theorem pow_lt (n : ℕ) : K ^ n < T := by
  rw [← opow_natCast]
  exact (isNormal_opow k1).strictMono (natCast_lt_omega0 _)

private theorem small_type {W : Type} [LinearOrder W] [WellFoundedLT W] :
    typeLT W < K ↔ Countable W := by
  rw [K, Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff, card_type,
    Cardinal.mk_le_aleph0_iff]

private theorem idx_full (U : Set Index) (hu : ¬ U.Countable) :
    typeLT U = K := by
  apply le_antisymm
  · exact (OrderEmbedding.subtype (· ∈ U)).ltEmbedding.ordinal_type_le.trans
      (type_toType _).le
  · exact le_of_not_gt fun h ↦ hu (countable_coe_iff.mp (small_type.mp h))

private theorem lower (A : Set V) (b : Ordinal.{0}) (U : Set Index) (hu : ¬U.Countable)
    (D : Index → Set V) (hd : ∀ i ∈ U, D i ⊆ A ∧ b ≤ inheritedType (D i))
    (sep : ∀ i ∈ U, ∀ j ∈ U, i < j → ∀ x ∈ D i, ∀ y ∈ D j, x < y) :
    b * K ≤ inheritedType A := by
  classical
  have emb (i : U) : Nonempty ((@LT.lt b.ToType _) ↪r (@LT.lt (D i.val) _)) := by
    apply type_le_iff'.mp
    rw [type_toType]
    exact (hd _ i.property).2
  let e := fun i ↦ (emb i).some
  let f : U × b.ToType → A := fun z ↦
    ⟨e z.1 z.2,(hd _ z.1.property).1 (e z.1 z.2).property⟩
  have h : type (Prod.Lex (@LT.lt U _) (@LT.lt b.ToType _)) ≤ typeLT A := by
    apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
    intro x y hxy
    cases hxy with
    | @left i a j c lt =>
      exact sep i.val i.property j.val j.property lt _ (e i a).property _ (e j c).property
    | right i lt => exact (e i).map_rel_iff.mpr lt
  rw [type_prod_lex, type_toType, idx_full U hu] at h
  exact h

theorem power_iff (A : Set V) (n : ℕ) :
    Power Index n A ↔ K ^ n ≤ inheritedType A := by
  classical
  induction n generalizing A with
  | zero =>
    rw [Power, pow_zero, one_le_iff_pos, pos_iff_ne_zero, inheritedType,
      type_ne_zero_iff_nonempty, nonempty_coe_sort]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · rintro ⟨U,hu,D,hd,sep⟩
      exact lower A _ U hu D (fun i hi ↦ ⟨(hd i hi).1,(ih _).mp (hd i hi).2⟩) sep
    · intro h
      let W := (K ^ n).ToType
      have le : type (Prod.Lex (@LT.lt Index _) (@LT.lt W _)) ≤ typeLT A := by
        rw [type_prod_lex, type_toType, type_toType]
        exact h
      obtain ⟨e⟩ := type_le_iff'.mp le
      let f : Index → W → V := fun i a ↦ (e (i,a)).val
      refine ⟨univ,index_uncountable,fun i ↦ range (f i),?_,?_⟩
      · intro i _
        refine ⟨?_,(ih _).mpr ?_⟩
        · rintro _ ⟨a,rfl⟩
          exact (e (i,a)).property
        · let g : W → range (f i) := fun a ↦ ⟨f i a, a,rfl⟩
          have l : typeLT W ≤ typeLT (range (f i)) := by
            apply (RelEmbedding.ofMonotone g ?_).ordinal_type_le
            intro a b hab
            exact e.map_rel_iff.mpr (Prod.Lex.right i hab)
          rw [type_toType] at l
          exact l
      · rintro i _ j _ hij _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
        exact e.map_rel_iff.mpr (Prod.Lex.left a b hij)

def cell (c : V → Index) (i : Index) : Set V := {x | c x = i}

private theorem upper (c : V → Index) (mc : Monotone c) (A : Set V)
    (U : Set Index) (cov : ∀ x ∈ A, c x ∈ U)
    (b : Ordinal.{0}) (bd : ∀ i ∈ U, inheritedType (A ∩ cell c i) ≤ b) :
    inheritedType A ≤ b * typeLT U := by
  classical
  have emb (i : U) : Nonempty ((@LT.lt (A ∩ cell c i.val : Set V) _) ↪r (@LT.lt b.ToType _)) := by
    apply type_le_iff'.mp
    rw [type_toType]
    exact bd _ i.property
  let e := fun i ↦ (emb i).some
  let idx : A → U := fun x ↦ ⟨c x.val,cov _ x.property⟩
  let elem (x : A) : ↥(A ∩ cell c (idx x).val : Set V) := ⟨x.val,x.property,rfl⟩
  let f : A → U × b.ToType := fun x ↦ (idx x, e (idx x) (elem x))
  have h : typeLT A ≤ type (Prod.Lex (@LT.lt U _) (@LT.lt b.ToType _)) := by
    apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
    intro x y hxy
    have l : idx x ≤ idx y := mc (le_of_lt (show x.val < y.val from hxy))
    rcases l.eq_or_lt with eq | lt
    · have aux (i j : U) (he : i = j) (a : ↥(A ∩ cell c i.val : Set V)) (z : ↥(A ∩ cell c j.val : Set V))
          (az : a.val < z.val) :
          Prod.Lex LT.lt LT.lt (i,e i a) (j,e j z) := by
        subst j
        exact Prod.Lex.right i ((e i).map_rel_iff.mpr az)
      exact aux _ _ eq (elem x) (elem y) hxy
    · exact Prod.Lex.left _ _ lt
  rw [type_prod_lex,type_toType] at h
  exact h

private theorem sigma_eq : S = ω ^ (K * (ω + 1)) := by
  have h : (ω : Ordinal.{0}) ^ K = K := by
    apply le_antisymm
    · apply (opow_le_of_isSuccLimit omega0_ne_zero (Cardinal.isSuccLimit_omega 1)).2
      intro a ha
      exact (isPrincipal_opow_omega 1 omega0_lt_omega_one ha).le
    · exact right_le_opow _ one_lt_omega0
  rw [opow_mul,h,opow_add,opow_one]

private theorem full_hit (c : V → Index) (mc : Monotone c)
    (size : ∀ i, inheritedType (cell c i) ≤ T) (A : Set V)
    (full : inheritedType A = S) (m : ℕ) : Hit (cell c) m A := by
  classical
  intro fail
  let U := {i | Power Index m (A ∩ cell c i)}
  let L := {x ∈ A | c x ∈ U}
  let R := {x ∈ A | c x ∉ U}
  have l : inheritedType L < S := by
    apply (upper c mc L U (fun x hx ↦ hx.2) T (fun i _ ↦
      (type_mono inter_subset_right).trans (size i))).trans_lt
    exact (isNormal_mul_right tp).strictMono (small_type.mpr (Set.Countable.to_subtype fail))
  have r : inheritedType R < S := by
    have b : ∀ i ∈ (univ : Set Index), inheritedType (R ∩ cell c i) ≤ K ^ m := by
      intro i _
      by_cases hi : i ∈ U
      · have emp : R ∩ cell c i = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          exact hx.1.2 ((show c x = i from hx.2).symm ▸ hi)
        rw [emp, inheritedType, type_eq_zero_iff_isEmpty.mpr (by infer_instance)]
        exact bot_le
      · exact (type_mono (show R ∩ cell c i ⊆ A ∩ cell c i from fun _ hx ↦ ⟨hx.1.1,hx.2⟩)).trans
          (le_of_not_ge (fun h ↦ hi ((power_iff _ _).mpr h)))
    have h := upper c mc R univ (fun _ _ ↦ mem_univ _) _ b
    rw [idx_full univ index_uncountable, ← pow_succ] at h
    exact (h.trans_lt (pow_lt _)).trans_le (Ordinal.le_mul_left T kp)
  have eq : L ∪ R = A := by
    ext x
    simp only [L,R,mem_ofPred_eq,mem_union]
    tauto
  rw [← eq,sigma_eq] at full
  rw [sigma_eq] at l r
  exact (omega_power_union _ _ _ full).elim l.ne r.ne

private theorem later {U : Set Index} (hu : ¬U.Countable) (i : Index) :
    ∃ j ∈ U, i < j := by
  by_contra! h
  apply hu
  apply ((past_countable i).insert i).mono
  intro j hj
  exact (h j hj).eq_or_lt.imp_right (fun h ↦ h)

private theorem hit_lower (c : V → Index) (mc : Monotone c) (A : Set V)
    (hit : ∀ n : ℕ, Hit (cell c) (n+1) A) : S ≤ inheritedType A := by
  classical
  by_contra! lt
  obtain ⟨b,hb,big⟩ := (lt_mul_iff_of_isSuccLimit (Cardinal.isSuccLimit_omega 1)).mp lt
  have le : typeLT A ≤ type (Prod.Lex (@LT.lt b.ToType _) (@LT.lt T.ToType _)) := by
    rw [type_prod_lex,type_toType,type_toType]
    exact big.le
  obtain ⟨e⟩ := type_le_iff'.mp le
  let _ : Countable b.ToType := small_type.mp (by rw [type_toType]; exact hb)
  let pos (x : A) := typein LT.lt (e x).2
  have bounds (x : A) : ∃ n : ℕ, pos x < K ^ n := by
    obtain ⟨a,ha,lt'⟩ := (lt_opow_of_isSuccLimit kp.ne' isSuccLimit_omega0).mp
      (typein_lt_self (e x).2)
    obtain ⟨n,rfl⟩ := lt_omega0.mp ha
    rw [opow_natCast] at lt'
    exact ⟨n,lt'⟩
  let U := {i | Power Index 1 (A ∩ cell c i)}
  let Q := fun z : b.ToType × ℕ ↦ fun i ↦ ∃ x : A, c x.val = i ∧
      (e x).1 = z.1 ∧ pos x < K ^ z.2
  obtain ⟨⟨u,n⟩,many⟩ := pick_common (U := U) (hit 0) Q (by
    intro i hi
    have ne : Nonempty ↥(A ∩ cell c i : Set V) :=
      type_ne_zero_iff_nonempty.mp (ne_of_gt ((show 0 < K ^ 1 by simpa using kp).trans_le
        ((power_iff _ _).mp hi)))
    obtain ⟨x,hx,hc⟩ := ne
    obtain ⟨m,hm⟩ := bounds ⟨x,hx⟩
    exact ⟨((e ⟨x,hx⟩).1,m),⟨x,hx⟩,hc,rfl,hm⟩)
  obtain ⟨i,hi⟩ := Set.nonempty_of_not_subset (s := {i ∈ U | Q (u,n) i}) (t := ∅)
    (fun h ↦ many (countable_empty.mono h))
  obtain ⟨x,hx,ex,_⟩ := hi.1.2
  obtain ⟨j,hj,ij⟩ := later (hit n) i
  obtain ⟨k,hk,jk⟩ := later many j
  obtain ⟨y,hy,ey,py⟩ := hk.2
  let B := A ∩ cell c j
  let inc (z : B) : A := ⟨z.val,z.property.1⟩
  have sandwich (z : B) : (e (inc z)).1 = u ∧ pos (inc z) < K ^ n := by
    have cz : c (inc z).val = j := z.property.2
    have xz : x < inc z := lt_of_not_ge (fun h ↦ ij.not_ge (cz ▸ hx ▸ mc (show (inc z).val ≤ x.val from h)))
    have zy : inc z < y := lt_of_not_ge (fun h ↦ jk.not_ge (hy ▸ cz ▸ mc (show y.val ≤ (inc z).val from h)))
    have lo : u ≤ (e (inc z)).1 := by
      have q := e.map_rel_iff.mpr xz
      change (e x).1 = u at ex
      rw [← ex]
      generalize e x = a, e (inc z) = w at q ⊢
      cases q with
      | left _ _ h => exact h.le
      | right => exact le_rfl
    change (e y).1 = u at ey
    have q := e.map_rel_iff.mpr zy
    unfold pos at py ⊢
    generalize e y = a, e (inc z) = w at q py ey lo ⊢
    cases q with
    | left _ _ h => exact (h.not_ge (ey.le.trans lo)).elim
    | right _ h => exact ⟨ey,((typein_lt_typein _).mpr h).trans py⟩
  let f : B → (K ^ n).ToType := fun z ↦ enum LT.lt
    ⟨pos (inc z),by rw [type_toType]; exact (sandwich z).2⟩
  have bd : typeLT B ≤ typeLT (K ^ n).ToType := by
    apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
    intro a z az
    have key (w : B) : typein LT.lt (f w) = pos (inc w) := typein_enum LT.lt _
    rw [← typein_lt_typein LT.lt,key,key]
    have q := e.map_rel_iff.mpr (show inc a < inc z from az)
    have eq := (sandwich a).1.trans (sandwich z).1.symm
    unfold pos
    generalize e (inc a) = s, e (inc z) = w at q eq ⊢
    cases q with
    | left _ _ h => exact (h.ne eq).elim
    | right _ h => exact (typein_lt_typein _).mpr h
  rw [type_toType] at bd
  have strict : K ^ n < K ^ (n+1) := by
    rw [← opow_natCast,← opow_natCast]
    exact (isNormal_opow k1).strictMono (by exact_mod_cast Nat.lt_succ_self n)
  exact strict.not_ge (((power_iff _ _).mp hj).trans bd)

theorem row_iff (c : V → Index) (mc : Monotone c)
    (size : ∀ i, inheritedType (cell c i) ≤ T) (A : Set V) :
    inheritedType A = S ↔ ∀ n : ℕ, Hit (cell c) (n+1) A := by
  constructor
  · exact fun h n ↦ full_hit c mc size A h _
  · intro h
    have u := upper c mc A univ (fun _ _ ↦ mem_univ _) T
      (fun i _ ↦ (type_mono inter_subset_right).trans (size i))
    rw [idx_full univ index_uncountable] at u
    exact le_antisymm u (hit_lower c mc A h)

variable {W : Type*}

def exactClass (Z : Set V) (F : V → Finset W) (s : Finset W) : Set V :=
  {x ∈ Z | F x = s}

def residual (Z : Set V) (F : V → Finset W) (A : Set W) : Set V :=
  {x ∈ Z | Disjoint (F x : Set W) A}

def family (c : V → Index) (Z : Set V) (F : V → Finset W)
    (m : ℕ) : Set (Finset W) :=
  {s | Hit (cell c) m (exactClass Z F s)}

omit [WellFoundedLT V] in
theorem pattern_iff [Countable W] (c : V → Index) (Z : Set V)
    (F : V → Finset W) (A : Set W) (m : ℕ) :
    Hit (cell c) m (residual Z F A) ↔
      ∃ s ∈ family c Z F m, Disjoint (s : Set W) A := by
  let J := {s : Finset W // Disjoint (s : Set W) A}
  have eq : residual Z F A = ⋃ s : J, exactClass Z F s.val := by
    ext x
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨F x,h.2⟩,h.1,rfl⟩
    · intro h
      obtain ⟨s,hz,he⟩ := mem_iUnion.mp h
      exact ⟨hz,he.symm ▸ s.property⟩
  rw [eq]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := hit_cover _ _ (fun i : J ↦ exactClass Z F i.val) h
    exact ⟨s.val,hs,s.property⟩
  · rintro ⟨s,hs,hd⟩ bad
    apply hs
    apply bad.mono
    intro i hi
    exact power_mono (fun x hx ↦ ⟨mem_iUnion.mpr ⟨⟨s,hd⟩,hx.1⟩,hx.2⟩) hi

theorem residual_full_iff [Countable W] (c : V → Index) (mc : Monotone c)
    (size : ∀ i, inheritedType (cell c i) ≤ T) (Z : Set V)
    (F : V → Finset W) (A : Set W) :
    inheritedType (residual Z F A) = S ↔
      ∀ n : ℕ, ∃ s ∈ family c Z F (n+1), Disjoint (s : Set W) A := by
  rw [row_iff c mc size]
  exact forall_congr' (fun _ ↦ pattern_iff _ _ _ _ _)

theorem family_nonempty [Countable W] (c : V → Index) (mc : Monotone c)
    (size : ∀ i, inheritedType (cell c i) ≤ T) (Z : Set V)
    (full : inheritedType Z = S) (F : V → Finset W) (m : ℕ) :
    (family c Z F m).Nonempty := by
  have h : residual Z F ∅ = Z := by ext; simp [residual]
  obtain ⟨s,hs,_⟩ := (pattern_iff c Z F ∅ m).mp (h.symm ▸ full_hit c mc size Z full m)
  exact ⟨s,hs⟩

section Across
variable {D : Type*}

def veto (b : D → ℕ → Set W) : Set W := ⋃ i, ⋃ n, b i n

def pool (Z : D → Set V) (v : D → V → W) (anc : W → Finset W)
    (b : D → ℕ → Set W) (i : D) (n : ℕ) : Set V :=
  {x ∈ Z i | (anc (v i x) : Set W) = b i n ∧ v i x ∉ veto b}

omit [WellFoundedLT V] in
private theorem hit_sub {A B : Set V} (c : V → Index) (m : ℕ)
    (sub : A ⊆ B) (h : Hit (cell c) m A) : Hit (cell c) m B := by
  intro bad
  apply h
  apply bad.mono
  exact fun _ hi ↦ power_mono (fun _ hx ↦ ⟨sub hx.1,hx.2⟩) hi

/-- The index type D can be any prescribed family of rows, including
an uncountable one. Only the earlier vertices for each row are countable.
Every selected pattern has to survive the union of ALL the vetoes. -/
theorem simultaneous_iff (c : V → Index) (mc : Monotone c)
    (size : ∀ i, inheritedType (cell c i) ≤ T)
    (Z : D → Set V) (v : D → V → W) (anc : W → Finset W)
    (early : ∀ i, ∃ E : Set W, E.Countable ∧ ∀ x ∈ Z i, (anc (v i x) : Set W) ⊆ E) :
    (∃ A : Set W, (∀ w ∈ A, Disjoint (anc w : Set W) A) ∧
      ∀ i, inheritedType {x ∈ Z i | v i x ∈ A} = S) ↔
    ∃ b : D → ℕ → Set W, (∀ i n, (b i n).Finite) ∧
      ∀ i n, Hit (cell c) (n+1) (pool Z v anc b i n) := by
  classical
  constructor
  · rintro ⟨A,anti,full⟩
    have pick (i : D) (n : ℕ) : ∃ s : Set W, s.Finite ∧ Disjoint s A ∧
        Hit (cell c) (n+1) {x ∈ Z i | v i x ∈ A ∧ (anc (v i x) : Set W) = s} := by
      obtain ⟨E,small,sub⟩ := early i
      let J := {s : Set W | s.Finite ∧ s ⊆ E ∧ Disjoint s A}
      have jc : J.Countable := by
        apply (Set.countable_ofPred_finite_subset small).mono
        intro s h
        exact ⟨h.1,h.2.1⟩
      let _ := jc.to_subtype
      let B (s : J) := {x ∈ Z i | v i x ∈ A ∧ (anc (v i x) : Set W) = s.val}
      have cov : {x ∈ Z i | v i x ∈ A} ⊆ ⋃ s : J, B s := by
        intro x hx
        exact mem_iUnion.mpr ⟨⟨_,(anc (v i x)).finite_toSet,sub x hx.1,
          anti _ hx.2⟩,hx.1,hx.2,rfl⟩
      obtain ⟨s,hs⟩ := hit_cover _ _ B (hit_sub c _ cov (full_hit c mc size _ (full i) _))
      exact ⟨s.val,s.property.1,s.property.2.2,hs⟩
    choose b fin good rich using pick
    refine ⟨b,fin,fun i n ↦ hit_sub c _ ?_ (rich i n)⟩
    rintro x ⟨hz,ha,he⟩
    refine ⟨hz,he,?_⟩
    intro h
    obtain ⟨j,k,hk⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (good j k) hk ha
  · rintro ⟨b,_,rich⟩
    let A : Set W := ⋃ i, ⋃ n, v i '' pool Z v anc b i n
    have safe (w : W) (hw : w ∈ A) : w ∉ veto b ∧ (anc w : Set W) ⊆ veto b := by
      obtain ⟨i,n,x,hx,rfl⟩ := mem_iUnion₂.mp hw
      exact ⟨hx.2.2,fun _ h ↦ mem_iUnion₂.mpr ⟨i,n,hx.2.1 ▸ h⟩⟩
    refine ⟨A,fun w hw ↦ disjoint_left.mpr (fun y hy ha ↦
      (safe y ha).1 ((safe w hw).2 hy)),fun i ↦ (row_iff c mc size _).mpr ?_⟩
    intro n
    exact hit_sub c _ (fun x hx ↦ ⟨hx.1,mem_iUnion₂.mpr ⟨i,n,x,hx,rfl⟩⟩) (rich i n)

end Across

/-- Each retained row uses at most one exact path per component.
With almost disjoint label sets the targets of a whole later row
inside a given earlier row form a finite set. -/
theorem finite_contacts {D : Type*} (L : D → Set ℕ) (R : D → Set W)
    (label : W → ℕ) (anc : W → Finset W) (path : D → ℕ → Finset W)
    (used : ∀ i, ∀ x ∈ R i, label x ∈ L i)
    (exactPath : ∀ i, ∀ x ∈ R i, anc x = path i (label x))
    (same : ∀ x y, y ∈ anc x → label y = label x)
    (i j : D) (ad : (L i ∩ L j).Finite) :
    {y ∈ R i | ∃ x ∈ R j, y ∈ anc x}.Finite := by
  apply (ad.biUnion (fun k _ ↦ (path j k).finite_toSet)).subset
  rintro y ⟨hy,x,hx,he⟩
  have hi := used i y hy
  rw [same x y he] at hi
  exact mem_iUnion₂.mpr ⟨label x,⟨hi,used j x hx⟩,
    (show y ∈ path j (label x) by rwa [← exactPath j x hx])⟩

/-- Remove all the vertices used as ancestors by a prescribed collection
of rows. This works whenever the removal has small type in each target
row, in particular for a countable collection of rows with countable past. -/
theorem erase_contacts {D : Type*} (R : D → Set V) (anc : V → Finset V)
    (full : ∀ i, inheritedType (R i) = S)
    (small : ∀ i, inheritedType {y ∈ R i | ∃ j, ∃ x ∈ R j, y ∈ anc x} < S) :
    ∃ A : Set V, (∀ x ∈ A, Disjoint (anc x : Set V) A) ∧
      ∀ i, inheritedType (R i ∩ A) = S := by
  classical
  let B := {y | ∃ j, ∃ x ∈ R j, y ∈ anc x}
  let A := (⋃ j, R j) \ B
  refine ⟨A,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx.1
    exact disjoint_left.mpr (fun y hy ha ↦ ha.2 ⟨j,x,hj,hy⟩)
  · intro i
    have eq : (R i ∩ A) ∪ (R i ∩ B) = R i := by
      ext x
      constructor
      · exact fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)
      · intro hx
        by_cases hb : x ∈ B
        · exact Or.inr ⟨hx,hb⟩
        · exact Or.inl ⟨hx,mem_iUnion.mpr ⟨i,hx⟩,hb⟩
    have h := full i
    rw [← eq,sigma_eq] at h
    have k : inheritedType (R i ∩ B) < S := small i
    rw [sigma_eq] at k ⊢
    exact (omega_power_union _ _ _ h).resolve_right k.ne

theorem countable_rows {D : Type*} [Countable D] (R : D → Set V) (anc : V → Finset V)
    (full : ∀ i, inheritedType (R i) = S)
    (early : ∀ j, ∃ E : Set V, E.Countable ∧ ∀ x ∈ R j, (anc x : Set V) ⊆ E) :
    ∃ A : Set V, (∀ x ∈ A, Disjoint (anc x : Set V) A) ∧
      ∀ i, inheritedType (R i ∩ A) = S := by
  choose E small sub using early
  apply erase_contacts R anc full
  intro i
  apply lt_of_lt_of_le (b := K)
  · apply small_type.mpr
    apply Set.Countable.to_subtype
    apply (countable_iUnion small).mono
    rintro y ⟨_,j,x,hx,hy⟩
    exact mem_iUnion.mpr ⟨j,sub j x hx hy⟩
  · calc
      K = 1 * K := (one_mul K).symm
      _ ≤ S := mul_le_mul_left (Order.one_le_iff_pos.mpr tp) K

end
end Erdos601.Patterns
#print axioms Erdos601.Patterns.power_iff
#print axioms Erdos601.Patterns.finite_contacts
#print axioms Erdos601.Patterns.erase_contacts
#print axioms Erdos601.Patterns.countable_rows
#print axioms Erdos601.Patterns.simultaneous_iff
#print axioms Erdos601.Patterns.row_iff
#print axioms Erdos601.Patterns.pattern_iff
#print axioms Erdos601.Patterns.residual_full_iff
#print axioms Erdos601.Patterns.family_nonempty
