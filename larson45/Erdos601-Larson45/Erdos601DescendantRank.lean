import Erdos601Patterns
import Erdos601CoverCompression
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-! Fixed-rank descent on stationary or unbounded row sets at ω₁^(ω+2). -/
namespace Erdos601.DescendantRank
open Set Ordinal Order Erdos601.Adaptive Erdos601.CohenRows Erdos601.Patterns
open Erdos601.VertexCover (cone rest covers reach)
open scoped Ordinal Cardinal
noncomputable section

variable {V : Type} [LinearOrder V] [WellFoundedLT V]

/-- Ordered rows with ordered, capped cells in each row. -/
structure Array (V : Type) [LinearOrder V] [WellFoundedLT V] where
  row : V → Index
  row_mono : Monotone row
  column : ∀ i : Index, cell row i → Index
  column_mono : ∀ i, Monotone (column i)
  cell_bound : ∀ i j, inheritedType (cell (column i) j) ≤ T
  ambient_bound : typeLT V ≤ threshold

namespace Array

variable (R : Array V)

def part (A : Set V) (i : Index) : Set (cell R.row i) := {x | x.val ∈ A}

def rank (A : Set V) (i : Index) (m : ℕ) : Prop :=
  Hit (cell (R.column i)) (m+1) (R.part A i)

def fullRows (A : Set V) : Set Index := {i | inheritedType (R.part A i) = S}

theorem full_iff (A : Set V) (i : Index) :
    i ∈ R.fullRows A ↔ ∀ m, R.rank A i m :=
  row_iff (R.column i) (R.column_mono i) (R.cell_bound i) (R.part A i)

theorem rank_mono {A B : Set V} {i : Index} {m : ℕ} (h : A ⊆ B)
    (good : R.rank A i m) : R.rank B i m := by
  intro bad
  apply good
  apply bad.mono
  intro j hj
  exact power_mono (fun _ hx ↦ ⟨h hx.1,hx.2⟩) hj

private theorem sigma_power : S = ω ^ (K * (ω + 1)) := by
  have h : (ω : Ordinal.{0}) ^ K = K := by
    apply le_antisymm
    · apply (opow_le_of_isSuccLimit omega0_ne_zero (Cardinal.isSuccLimit_omega 1)).2
      intro a ha
      exact (isPrincipal_opow_omega 1 omega0_lt_omega_one ha).le
    · exact right_le_opow _ one_lt_omega0
  rw [opow_mul,h,opow_add,opow_one]

private theorem sigma_mul : S * K = threshold.{0} := by
  have e : (ω + 2 : Ordinal.{0}) = ω + 1 + 1 := by rw [add_assoc,one_add_one_eq_two]
  unfold threshold
  rw [e, opow_add, opow_add, opow_one]

private theorem index_type {U : Set Index} (many : ¬U.Countable) : typeLT U = K := by
  apply le_antisymm
  · exact (OrderEmbedding.subtype (· ∈ U)).ltEmbedding.ordinal_type_le.trans
      (type_toType _).le
  · apply le_of_not_gt
    intro h
    apply many
    apply Cardinal.le_aleph0_iff_set_countable.mp
    have hc := Cardinal.lt_omega_iff_card_lt.mp h
    rw [card_type] at hc
    exact Cardinal.lt_aleph_one_iff.mp hc

/-- An uncountable collection of full rows suffices for actual inherited
type θ. The proof only uses the easy direction of the outer row test. -/
theorem full_of_many_rows (A : Set V) (many : ¬ (R.fullRows A).Countable) :
    inheritedType A = threshold := by
  classical
  let U := R.fullRows A
  have em (i : U) : Nonempty ((@LT.lt S.ToType _) ↪r (@LT.lt (R.part A i.val) _)) := by
    apply type_le_iff'.mp
    rw [type_toType]
    exact i.property.symm.le
  let e := fun i ↦ (em i).some
  let f : U × S.ToType → A := fun z ↦
    ⟨(e z.1 z.2).val.val,(e z.1 z.2).property⟩
  have bd : type (Prod.Lex (@LT.lt U _) (@LT.lt S.ToType _)) ≤ typeLT A := by
    apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
    intro x y hxy
    cases hxy with
    | @left i a j b lt =>
      change (f (i,a)).val < (f (j,b)).val
      apply lt_of_not_ge
      intro h
      have hh := R.row_mono h
      change R.row (e j b).val.val ≤ R.row (e i a).val.val at hh
      rw [show R.row (e j b).val.val = j.val from (e j b).val.property,
        show R.row (e i a).val.val = i.val from (e i a).val.property] at hh
      exact lt.not_ge hh
    | right i lt => exact (e i).map_rel_iff.mpr lt
  rw [type_prod_lex,type_toType,index_type many,sigma_mul] at bd
  exact le_antisymm ((OrderEmbedding.subtype (· ∈ A)).ltEmbedding.ordinal_type_le.trans
    R.ambient_bound) bd

theorem countable_fullRows_of_small (A : Set V) (h : inheritedType A < threshold) :
    (R.fullRows A).Countable := by
  by_contra hn
  exact h.ne (R.full_of_many_rows A hn)

/-- Failure of one fixed rank in the deleted part preserves every rank
of a full row. -/
theorem full_row_after_delete {A D : Set V} {i : Index} {m : ℕ}
    (full : i ∈ R.fullRows A) (bad : ¬ R.rank (A ∩ D) i m) :
    i ∈ R.fullRows (A \ D) := by
  classical
  have eq : R.part (A \ D) i ∪ R.part (A ∩ D) i = R.part A i := by
    ext x
    simp only [part,mem_union,mem_ofPred_eq,mem_sdiff,mem_inter_iff]
    tauto
  have hfull : inheritedType (R.part (A \ D) i ∪ R.part (A ∩ D) i) = S := by
    rw [eq]
    exact full
  rw [sigma_power] at hfull
  have h := omega_power_union _ _ _ hfull
  rw [← sigma_power] at h
  exact h.resolve_right (fun h' ↦ bad ((R.full_iff _ i).mp h' m))

def success (p : V → List V) (X : Set V) (v : V) (m : ℕ) : Set Index :=
  {i | R.rank (X ∩ cone p v) i m}

def weakStat (p : V → List V) (X : Set V) (m : ℕ) : Set V :=
  {v ∈ X | ¬ IsStationary (R.success p X v m)}

def weakBdd (p : V → List V) (X : Set V) (m : ℕ) : Set V :=
  {v ∈ X | BddAbove (R.success p X v m)}

/-- Countable primeness identifies the success set of a countable cone
union with the union of the individual success sets at the same rank. -/
theorem countable_cone_success (p : V → List V) (X B : Set V)
    (count : B.Countable) (m : ℕ) :
    {i | R.rank (X ∩ reach p B) i m} = ⋃ b ∈ B, R.success p X b m := by
  classical
  let _ : Countable B := count.to_subtype
  ext i
  have heq : R.part (X ∩ reach p B) i =
      ⋃ b : B, R.part (X ∩ cone p b.val) i := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp hx.2
      exact mem_iUnion.mpr ⟨⟨b,hb⟩,hx.1,h⟩
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact ⟨hb.1,mem_iUnion₂.mpr ⟨b.val,b.property,hb.2⟩⟩
  constructor
  · intro hx
    change Hit (cell (R.column i)) (m+1) (R.part (X ∩ reach p B) i) at hx
    rw [heq] at hx
    obtain ⟨b,hb⟩ := hit_cover _ _ _ hx
    exact mem_iUnion₂.mpr ⟨b.val,b.property,hb⟩
  · intro hx
    obtain ⟨b,hb,good⟩ := mem_iUnion₂.mp hx
    exact R.rank_mono (fun _ h ↦ ⟨h.1,mem_iUnion₂.mpr ⟨b,hb,h.2⟩⟩) good

private theorem index_cof : Order.cof Index ≠ ℵ₀ := by
  change Order.cof (ω₁ : Ordinal.{0}).ToType ≠ ℵ₀
  rw [cof_toType,Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one.ne'

theorem countable_iff_bdd (E : Set Index) : E.Countable ↔ BddAbove E := by
  constructor
  · intro small
    have iCount (i : Index) : (Iic i).Countable :=
      ((past_countable i).insert i).mono (fun a h ↦ h.eq_or_lt.imp_right id)
    have ng : ¬ (univ : Set Index) ⊆ ⋃ i ∈ E, Iic i :=
      fun h ↦ index_uncountable ((small.biUnion (fun i _ ↦ iCount i)).mono h)
    obtain ⟨j,_,hj⟩ := not_subset.mp ng
    exact ⟨j,fun i hi ↦ le_of_not_ge (fun le ↦ hj (mem_iUnion₂.mpr ⟨i,hi,le⟩))⟩
  · rintro ⟨i,hi⟩
    exact ((past_countable i).insert i).mono
      (fun a ha ↦ (hi ha).eq_or_lt.imp_right id)

private theorem tail_club (i : Index) : IsClub (Ici i) := by
  refine ⟨?_,fun j ↦ ⟨max i j,mem_Ici.mpr (le_max_left _ _),le_max_right _ _⟩⟩
  intro t sub nonempty _ c lub
  obtain ⟨x,hx⟩ := nonempty
  exact (sub hx).trans (lub.1 hx)

theorem stationary_uncountable {E : Set Index} (sta : IsStationary E) : ¬ E.Countable := by
  intro h
  have small (i : Index) : (Iic i).Countable :=
    ((past_countable i).insert i).mono (fun a hx ↦ hx.eq_or_lt.imp_right id)
  have ng : ¬ (univ : Set Index) ⊆ ⋃ i ∈ E, Iic i :=
    fun s ↦ index_uncountable ((h.biUnion (fun i _ ↦ small i)).mono s)
  obtain ⟨j,_,hj⟩ := not_subset.mp ng
  obtain ⟨i,hi,ji⟩ := sta (tail_club j)
  exact hj (mem_iUnion₂.mpr ⟨i,hi,ji⟩)

theorem stat_inter_club {E C : Set Index} (hE : IsStationary E) (hC : IsClub C) :
    IsStationary (E ∩ C) := by
  intro D hD
  obtain ⟨i,hi,hci,hdi⟩ := hE (hC.inter index_cof hD)
  exact ⟨i,⟨hi,hci⟩,hdi⟩

theorem escape_stat (p : V → List V) (X B : Set V) (m : ℕ)
    (sub : B ⊆ R.weakStat p X m) (cnt : B.Countable)
    (many : IsStationary (R.fullRows (R.weakStat p X m))) :
    IsStationary (R.fullRows (rest p (R.weakStat p X m) B)) := by
  classical
  let _ : Countable B := cnt.to_subtype
  have fail (b : B) := (sub b.property).2
  choose D club disj using fun b : B ↦ not_isStationary_iff.mp (fail b)
  have cd : IsClub (⋂ b : B, D b) := IsClub.iInter_of_countable index_cof club
  apply (stat_inter_club many cd).mono
  rintro i ⟨hi,hD⟩
  refine R.full_row_after_delete (m := m) hi ?_
  intro h
  have hsub : R.weakStat p X m ∩ reach p B ⊆ X ∩ reach p B :=
    fun _ hx ↦ ⟨hx.1.1,hx.2⟩
  have hr := R.rank_mono hsub h
  have he : i ∈ {j | R.rank (X ∩ reach p B) j m} := hr
  rw [R.countable_cone_success p X B cnt m] at he
  obtain ⟨b,hb,hs⟩ := mem_iUnion₂.mp he
  exact Set.disjoint_left.mp (disj ⟨b,hb⟩) hs (mem_iInter.mp hD ⟨b,hb⟩)

theorem escape_bdd (p : V → List V) (X B : Set V) (m : ℕ)
    (sub : B ⊆ R.weakBdd p X m) (cnt : B.Countable)
    (many : ¬ BddAbove (R.fullRows (R.weakBdd p X m))) :
    ¬ BddAbove (R.fullRows (rest p (R.weakBdd p X m) B)) := by
  classical
  let _ : Countable B := cnt.to_subtype
  have small (b : B) : (R.success p X b.val m).Countable :=
    (countable_iff_bdd _).mpr (sub b.property).2
  have hsing : (⋃ b ∈ B, R.success p X b m).Countable := cnt.biUnion (fun b hb ↦ small ⟨b,hb⟩)
  intro bad
  apply many ((countable_iff_bdd _).mp ?_)
  apply (((countable_iff_bdd _).mpr bad).union hsing).mono
  intro i hi
  by_cases h : i ∈ ⋃ b ∈ B, R.success p X b m
  · exact Or.inr h
  · refine Or.inl (R.full_row_after_delete (m := m) hi ?_)
    intro hRank
    apply h
    rw [← R.countable_cone_success p X B cnt m]
    exact R.rank_mono (fun _ hx ↦ ⟨hx.1.1,hx.2⟩) hRank

theorem no_stationary_full_weak (p : V → List V) (cov : covers p) (X : Set V) (m : ℕ) :
    ¬ IsStationary (R.fullRows (R.weakStat p X m)) := by
  intro h
  obtain ⟨B,sub,cnt,lt⟩ := cov _ (R.full_of_many_rows _ (stationary_uncountable h))
  exact stationary_uncountable (R.escape_stat p X B m sub cnt h)
    (R.countable_fullRows_of_small _ lt)

theorem no_unbounded_full_weak (p : V → List V) (cov : covers p) (X : Set V) (m : ℕ) :
    BddAbove (R.fullRows (R.weakBdd p X m)) := by
  classical
  by_contra h
  have hf := R.full_of_many_rows (R.weakBdd p X m) (fun hc ↦ h ((countable_iff_bdd _).mp hc))
  obtain ⟨B,sub,cnt,lt⟩ := cov _ hf
  exact R.escape_bdd p X B m sub cnt h
    ((countable_iff_bdd _).mp (R.countable_fullRows_of_small _ lt))

private theorem full_after_weak_part {X L : Set V} {i : Index}
    (full : i ∈ R.fullRows X) (weak : i ∉ R.fullRows L) :
    i ∈ R.fullRows (X \ L) := by
  classical
  have h : ¬ ∀ k, R.rank L i k := fun h ↦ weak ((R.full_iff L i).mpr h)
  obtain ⟨k,bad⟩ := not_forall.mp h
  exact R.full_row_after_delete (m := k) full
    (fun h' ↦ bad (R.rank_mono inter_subset_right h'))

/-- The stationary-rank rich part is full in each originally full row
on a club that can depend on the chosen set and rank. -/
theorem strong_stat_on_club (p : V → List V) (cov : covers p) (X : Set V) (m : ℕ) :
    ∃ C : Set Index, IsClub C ∧
      (R.fullRows X ∩ C) ⊆ R.fullRows (X \ R.weakStat p X m) := by
  obtain ⟨C,hC,disj⟩ := not_isStationary_iff.mp (R.no_stationary_full_weak p cov X m)
  exact ⟨C,hC,fun _ hi ↦ R.full_after_weak_part hi.1
    (fun h ↦ Set.disjoint_left.mp disj h hi.2)⟩

/-- With bounded rank-support as weakness, the same holds on a tail. -/
theorem strong_unbounded_on_tail (p : V → List V) (cov : covers p) (X : Set V) (m : ℕ) :
    ∃ b : Index, (R.fullRows X ∩ Ioi b) ⊆ R.fullRows (X \ R.weakBdd p X m) := by
  obtain ⟨b,hb⟩ := R.no_unbounded_full_weak p cov X m
  exact ⟨b,fun _ hi ↦ R.full_after_weak_part hi.1
    (fun h ↦ (mem_Ioi.mp hi.2).not_ge (hb h))⟩

/-- A common club for the row conclusions. The rich subset in a row
still depends on the requested rank. -/
theorem strong_all_ranks_on_club (p : V → List V) (cov : covers p) (X : Set V) :
    ∃ C : Set Index, IsClub C ∧
      ∀ i ∈ (R.fullRows X ∩ C), ∀ m, i ∈ R.fullRows (X \ R.weakStat p X m) := by
  classical
  choose C hC sub using fun m ↦ R.strong_stat_on_club p cov X m
  refine ⟨⋂ m, C m,IsClub.iInter_of_countable index_cof hC,fun i hi m ↦ ?_⟩
  exact sub m ⟨hi.1,mem_iInter.mp hi.2 m⟩

/-- A countable witness can be pruned separately at each fixed rank.
The retained witness is not asserted to be independent of the rank. -/
theorem prune_rank_on_club (p : V → List V) (X B : Set V) (cnt : B.Countable) (m : ℕ) :
    ∃ C : Set Index, IsClub C ∧ ∀ i ∈ C,
      R.rank (X ∩ reach p B) i m ↔
        R.rank (X ∩ reach p {v ∈ B | IsStationary (R.success p X v m)}) i m := by
  classical
  let good : Set V := {v ∈ B | IsStationary (R.success p X v m)}
  let bad : Set V := {v ∈ B | ¬ IsStationary (R.success p X v m)}
  have cg : good.Countable := cnt.mono (fun _ h ↦ h.1)
  let _ : Countable bad := (cnt.mono (show bad ⊆ B from fun _ h ↦ h.1)).to_subtype
  choose D club avoid using fun v : bad ↦ not_isStationary_iff.mp v.property.2
  refine ⟨⋂ v : bad, D v,IsClub.iInter_of_countable index_cof club,fun i hi ↦ ?_⟩
  change i ∈ {j | R.rank (X ∩ reach p B) j m} ↔
    i ∈ {j | R.rank (X ∩ reach p good) j m}
  rw [R.countable_cone_success p X B cnt m,R.countable_cone_success p X good cg m]
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp h
    by_cases hs : IsStationary (R.success p X v m)
    · exact mem_iUnion₂.mpr ⟨v,⟨hv,hs⟩,h⟩
    · let w : bad := ⟨v,hv,hs⟩
      exact (Set.disjoint_left.mp (avoid w) h (mem_iInter.mp hi w)).elim
  · intro h
    obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨v,hv.1,h⟩


/-- Diagonal intersection of clubs in the actual row order ω₁. -/
theorem diagonal_club (D : Index → Set Index) (club : ∀ j, IsClub (D j)) :
    IsClub {i | ∀ j < i, i ∈ D j} := by
  classical
  have above (i : Index) : ∃ b : Index, i < b := by
    have h : ¬ BddAbove (univ : Set Index) :=
      fun bd ↦ index_uncountable ((countable_iff_bdd _).mpr bd)
    obtain ⟨b,_,ib⟩ := not_bddAbove_iff.mp h i
    exact ⟨b,ib⟩
  have tail_lub {U : Set Index} {z j : Index} (lub : IsLUB U z) (lt : j < z) :
      (U ∩ Ioi j).Nonempty ∧ IsLUB (U ∩ Ioi j) z := by
    have ne : ∃ s ∈ U, j < s := by
      by_contra! h
      exact lt.not_ge (lub.2 h)
    obtain ⟨s,hs,hj⟩ := ne
    refine ⟨⟨s,hs,hj⟩,⟨fun x hx ↦ lub.1 hx.1,fun b hb ↦ lub.2 ?_⟩⟩
    intro x hx
    by_cases xj : j < x
    · exact hb ⟨hx,xj⟩
    · exact (le_of_not_gt xj).trans (hj.le.trans (hb ⟨hs,hj⟩))
  refine ⟨?_,?_⟩
  · intro U sub _ _ z lub j lt
    obtain ⟨ne,h⟩ := tail_lub lub lt
    exact (club j).isLUB_mem (fun x hx ↦ sub hx.1 j hx.2) ne h
  · intro a
    have step (i : Index) : ∃ b : Index, i < b ∧ ∀ j ≤ i, b ∈ D j := by
      let _ := ((countable_iff_bdd (Iic i)).mpr ⟨i,fun _ h ↦ h⟩).to_subtype
      have hc : IsClub (⋂ j : Iic i, D j.val) := IsClub.iInter_of_countable index_cof
        (fun j ↦ club j.val)
      obtain ⟨u,iu⟩ := above i
      obtain ⟨b,hb,ub⟩ := hc.isCofinal u
      exact ⟨b,iu.trans_le ub,fun j hj ↦ mem_iInter.mp hb ⟨j,hj⟩⟩
    choose next lt keep using step
    let s : ℕ → Index := Nat.rec a (fun _ b ↦ next b)
    have inc : StrictMono s := strictMono_nat_of_lt_succ (fun n ↦ lt (s n))
    obtain ⟨b,hb⟩ := (countable_iff_bdd (range s)).mp (countable_range _)
    let U := upperBounds (range s)
    have ne : U.Nonempty := ⟨b,hb⟩
    let z := wellFounded_lt.min U ne
    have lub : IsLUB (range s) z :=
      ⟨wellFounded_lt.min_mem _ ne,fun d hd ↦ le_of_not_gt (wellFounded_lt.not_lt_min _ hd)⟩
    refine ⟨z,?_ ,lub.1 ⟨0,rfl⟩⟩
    intro j hj
    obtain ⟨n,jn⟩ : ∃ n, j < s n := by
      by_contra! h
      exact hj.not_ge (lub.2 (by rintro _ ⟨n,rfl⟩; exact h n))
    have snz : s n < z := (inc (Nat.lt_succ_self n)).trans_le (lub.1 ⟨n+1,rfl⟩)
    obtain ⟨ne,h⟩ := tail_lub lub snz
    apply (club j).isLUB_mem _ ne h
    rintro _ ⟨⟨m,rfl⟩,nm⟩
    have mn : n < m := inc.lt_iff_lt.mp nm
    cases m with
    | zero => exact (Nat.not_lt_zero _ mn).elim
    | succ k =>
      exact keep (s k) j (jn.le.trans (inc.monotone (Nat.le_of_lt_succ mn)))

/-- With regressive codes for strict contacts, a single diagonal club
handles every weak vertex when looking at earlier ancestors. -/
theorem weak_strict_rank_on_club (p : V → List V) (X : Set V) (m : ℕ)
    (code : V → Index) (inj : Function.Injective code)
    (early : ∀ v ∈ X, ∀ x ∈ X, PathAncestor p v x → code v < R.row x) :
    ∃ C : Set Index, IsClub C ∧ ∀ i ∈ C,
      ¬ R.rank {x ∈ X | ∃ v ∈ R.weakStat p X m, PathAncestor p v x} i m := by
  classical
  let L := R.weakStat p X m
  choose D club disj using fun v : L ↦ not_isStationary_iff.mp v.property.2
  let F (j : Index) := if h : ∃ v : L, code v.val = j then D h.choose else univ
  have hF (j : Index) : IsClub (F j) := by
    dsimp [F]
    split
    · exact club _
    · exact .univ
  refine ⟨_,diagonal_club F hF,fun i hi good ↦ ?_⟩
  let A : Set V := {v ∈ L | code v < i}
  have small : A.Countable := ((past_countable i).preimage inj).mono (fun _ h ↦ h.2)
  have hit : i ∈ {j | R.rank (X ∩ reach p A) j m} := by
    intro bad
    apply good
    apply bad.mono
    intro j hj
    apply power_mono _ hj
    intro x hx
    obtain ⟨v,hv,hvx⟩ := hx.1.2
    exact ⟨⟨hx.1.1,mem_iUnion₂.mpr ⟨v,⟨hv,
      ((early v hv.1 x.val hx.1.1 hvx).trans_le x.property.le)⟩,hvx.1⟩⟩,hx.2⟩
  rw [R.countable_cone_success p X A small m] at hit
  obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp hit
  let w : L := ⟨v,hv.1⟩
  have hi' : i ∈ F (code v) := hi (code v) hv.2
  have ex : ∃ w : L, code w.val = code v := ⟨w,rfl⟩
  have ew : ex.choose = w := Subtype.ext (inj ex.choose_spec)
  have mem : i ∈ D w := by
    change i ∈ (if h : ∃ w : L, code w.val = code v then D h.choose else univ) at hi'
    rwa [dif_pos ex,ew] at hi'
  exact Set.disjoint_left.mp (disj w) h mem

/-- In the earlier-contact situation the minimal weak vertices give
an explicit full antichain if the weak set has stationarily many full rows. -/
theorem antichain_of_stationary_weak (p : V → List V) (X : Set V) (m : ℕ)
    (code : V → Index) (inj : Function.Injective code)
    (early : ∀ v ∈ X, ∀ x ∈ X, PathAncestor p v x → code v < R.row x)
    (large : IsStationary (R.fullRows (R.weakStat p X m))) :
    ∃ A ⊆ R.weakStat p X m, GraphIndependent (pathComparability p) A ∧
      IsStationary (R.fullRows A) ∧ inheritedType A = threshold := by
  obtain ⟨C,hC,avoid⟩ := R.weak_strict_rank_on_club p X m code inj early
  let L := R.weakStat p X m
  let P : Set V := {x ∈ X | ∃ v ∈ L, PathAncestor p v x}
  let A := L \ P
  have sta : IsStationary (R.fullRows A) := by
    apply (stat_inter_club large hC).mono
    intro i hi
    exact R.full_row_after_delete (m := m) hi.1
      (fun good ↦ avoid i hi.2 (R.rank_mono inter_subset_right good))
  refine ⟨A,sdiff_subset,?_,sta,R.full_of_many_rows A (stationary_uncountable sta)⟩
  intro a b ha hb ed
  exact ed.elim
    (fun ab ↦ hb.2 ⟨hb.1.1,a,ha.1,ab⟩)
    (fun ba ↦ ha.2 ⟨ha.1.1,b,hb.1,ba⟩)

end Array
end
end Erdos601.DescendantRank

#print axioms Erdos601.DescendantRank.Array.full_of_many_rows
#print axioms Erdos601.DescendantRank.Array.full_row_after_delete
#print axioms Erdos601.DescendantRank.Array.countable_cone_success
#print axioms Erdos601.DescendantRank.Array.escape_stat
#print axioms Erdos601.DescendantRank.Array.escape_bdd
#print axioms Erdos601.DescendantRank.Array.no_stationary_full_weak
#print axioms Erdos601.DescendantRank.Array.no_unbounded_full_weak
#print axioms Erdos601.DescendantRank.Array.strong_stat_on_club
#print axioms Erdos601.DescendantRank.Array.strong_unbounded_on_tail
#print axioms Erdos601.DescendantRank.Array.strong_all_ranks_on_club
#print axioms Erdos601.DescendantRank.Array.prune_rank_on_club
#print axioms Erdos601.DescendantRank.Array.diagonal_club
#print axioms Erdos601.DescendantRank.Array.weak_strict_rank_on_club
#print axioms Erdos601.DescendantRank.Array.antichain_of_stationary_weak
