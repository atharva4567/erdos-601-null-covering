import Erdos601DescendantRank
import Mathlib.SetTheory.Cardinal.Continuum

/-! CH permits persistent stationary contact in a forest of stars.
The ordinal realization uses the block partition described in the notes. -/
namespace Erdos601.StationaryColors

open Set Ordinal Order Adaptive DescendantRank.Array
open scoped Cardinal Ordinal
noncomputable section

variable {V : Type} (row : V → Index) (label : V → ℕ)

/-- A request gives infinitely many candidates in distinct rows and labels. -/
structure Request where
  points : Set V
  countable : points.Countable
  infinite : points.Infinite
  row_injective : points.InjOn row
  label_injective : points.InjOn label

structure Batch (E : Set (Request row label)) where
  points : Set V
  supported : points ⊆ ⋃ q : E, q.val.points
  meets : ∀ q ∈ E, (points ∩ q.points).Nonempty
  row_injective : points.InjOn row
  label_injective : points.InjOn label
  spare : (label '' points)ᶜ.Infinite

/-- One countable batch can meet every eligible request while leaving
infinitely many labels unused. -/
theorem batch {E : Set (Request row label)} (countable : E.Countable) :
    Nonempty (Batch row label E) := by
  classical
  by_cases empty : E = ∅
  · subst E
    exact ⟨⟨∅,empty_subset _, by simp,injOn_empty _,injOn_empty _,by simpa using
      (infinite_univ : (univ : Set ℕ).Infinite)⟩⟩
  have ne : Nonempty E := nonempty_coe_sort.mpr (nonempty_iff_ne_empty.mpr empty)
  let := ne
  let := countable.to_subtype
  obtain ⟨q,hq⟩ := exists_surjective_nat E
  have step (n : ℕ) (prev : ∀ j : ℕ, j < n → V) :
      ∃ v ∈ (q n).val.points, ∀ j (h : j < n),
        row v ≠ row (prev j h) ∧ label (prev j h) + 1 < label v := by
    let oldRow : ↥(Iio n : Set ℕ) → Index := fun j ↦ row (prev j.val j.property)
    let oldLabel : ↥(Iio n : Set ℕ) → ℕ := fun j ↦ label (prev j.val j.property) + 1
    let : Finite ↥(Iio n : Set ℕ) := (finite_Iio n).to_subtype
    obtain ⟨b,hb⟩ := (finite_range oldLabel).bddAbove
    let Q := (q n).val
    have busy : (Q.points ∩ row ⁻¹' range oldRow).Finite := by
      apply Set.Finite.of_finite_image (f := row)
      · exact (finite_range oldRow).subset (fun _ ⟨_,hx,eq⟩ ↦ eq ▸ hx.2)
      · exact Q.row_injective.mono inter_subset_left
    have low : (Q.points ∩ label ⁻¹' Iic b).Finite := by
      apply Set.Finite.of_finite_image (f := label)
      · exact (finite_Iic b).subset (fun _ ⟨_,hx,eq⟩ ↦ eq ▸ hx.2)
      · exact Q.label_injective.mono inter_subset_left
    obtain ⟨v,hv,avoid⟩ := (Q.infinite.sdiff (busy.union low)).nonempty
    refine ⟨v,hv,fun j hj ↦ ⟨?_,?_⟩⟩
    · intro eq
      exact avoid (Or.inl ⟨hv,⟨⟨j,hj⟩,eq.symm⟩⟩)
    · apply (hb (mem_range_self (⟨j,hj⟩ : ↥(Iio n : Set ℕ)))).trans_lt
      exact lt_of_not_ge (fun h ↦ avoid (Or.inr ⟨hv,h⟩))
  let f (n : ℕ) : V := Nat.strongRecOn n fun i h ↦ (step i h).choose
  have hf (n : ℕ) : f n ∈ (q n).val.points ∧ ∀ j < n,
      row (f n) ≠ row (f j) ∧ label (f j) + 1 < label (f n) := by
    have eq : f n = (step n (fun j _ ↦ f j)).choose := Nat.strongRecOn_eq _ _
    rw [eq]
    exact (step n (fun j _ ↦ f j)).choose_spec
  have increasing : StrictMono (label ∘ f) := fun _ _ h ↦
    lt_trans (Nat.lt_succ_self _) ((hf _).2 _ h).2
  have different : Function.Injective (row ∘ f) := by
    intro i j eq
    rcases lt_trichotomy i j with lt | h | gt
    · exact False.elim (((hf j).2 i lt).1 eq.symm)
    · exact h
    · exact False.elim (((hf i).2 j gt).1 eq)
  refine ⟨⟨range f,?_,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨q n,(hf n).1⟩
  · intro p hp
    obtain ⟨n,eq⟩ := hq ⟨p,hp⟩
    have mem := (hf n).1
    rw [eq] at mem
    exact ⟨f n,mem_range_self n,mem⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    exact congrArg f (different eq)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    exact congrArg f (increasing.injective eq)
  · have spareMono : StrictMono (fun n ↦ label (f n) + 1) :=
      fun _ _ h ↦ Nat.add_lt_add_right (increasing h) _
    refine (infinite_range_of_injective spareMono.injective).mono ?_
    rintro _ ⟨i,rfl⟩ ⟨_,⟨j,rfl⟩,eq⟩
    rcases lt_or_ge i j with h | h
    · exact (Nat.ne_of_lt ((hf j).2 i h).2) eq.symm
    · exact (Nat.ne_of_lt (Nat.lt_succ_of_le (increasing.monotone h))) eq

theorem code_exists (CH : (𝔠 : Cardinal.{0}) = ℵ₁) (size : #V ≤ ℵ₁) :
    Nonempty (Request row label ↪ Index) := by
  classical
  have enumerate (q : Request row label) : ∃ f : ℕ → V, q.points = range f :=
    q.countable.exists_eq_range q.infinite.nonempty
  let f : Request row label → ℕ → V := fun q ↦ (enumerate q).choose
  have injective : Function.Injective f := by
    intro q r eq
    cases q with
    | mk sq hq iq rq lq =>
      cases r with
      | mk sr hr ir rr lr =>
        have hs := congrArg range eq
        change range (enumerate ⟨sq,hq,iq,rq,lq⟩).choose =
          range (enumerate ⟨sr,hr,ir,rr,lr⟩).choose at hs
        rw [← (enumerate ⟨sq,hq,iq,rq,lq⟩).choose_spec,
          ← (enumerate ⟨sr,hr,ir,rr,lr⟩).choose_spec] at hs
        cases hs
        rfl
  apply (Cardinal.le_def _ _).mp
  calc
    #(Request row label) ≤ #(ℕ → V) := Cardinal.mk_le_of_injective injective
    _ = #V ^ ℵ₀ := by simp
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right (by rwa [CH])
    _ = #(Index) := by rw [Cardinal.continuum_power_aleph0,CH,Cardinal.mk_toType,card_omega]

def Root (p : Index → Set V) (v : V) : Prop :=
  ∀ w ∈ p (row v), label w ≠ label v

structure Forest (d : V → Index) (code : Request row label ↪ Index) where
  parents : Index → Set V
  ordered : ∀ v, row v ≤ d v
  earlier : ∀ {i v}, v ∈ parents i → d v < i
  roots : ∀ {i v}, v ∈ parents i → Root row label parents v
  row_injective : ∀ i, (parents i).InjOn row
  label_injective : ∀ i, (parents i).InjOn label
  spare : ∀ i, (label '' parents i)ᶜ.Infinite
  meets : ∀ q i, code q < i → (∀ v ∈ q.points, d v < i) →
    (∀ v ∈ q.points, Root row label parents v) → (parents i ∩ q.points).Nonempty

/-- Make each later row realize a batch supported on earlier roots. -/
theorem forest (d : V → Index) (code : Request row label ↪ Index)
    (order : ∀ v, row v ≤ d v) : Nonempty (Forest row label d code) := by
  classical
  let eligible (i : Index) (prev : ∀ j : Index, j < i → Set V) :
      Set (Request row label) :=
    {q | code q < i ∧ ∀ v ∈ q.points, ∃ h : d v < i,
      ∀ w ∈ prev (row v) ((order v).trans_lt h), label w ≠ label v}
  have countable (i : Index) (prev : ∀ j : Index, j < i → Set V) :
      (eligible i prev).Countable :=
    (Set.Countable.preimage (past_countable i) code.injective).mono (fun _ h ↦ h.1)
  let chooseBatch (i : Index) (prev : ∀ j : Index, j < i → Set V) :=
    (batch row label (countable i prev)).some
  let p : Index → Set V := WellFounded.fix wellFounded_lt (fun i prev ↦ (chooseBatch i prev).points)
  let current (i : Index) := chooseBatch i (fun j _ ↦ p j)
  have eq (i : Index) : p i = (current i).points := WellFounded.fix_eq _ _ _
  have supported {i v} (member : v ∈ p i) : ∃ q ∈ eligible i (fun j _ ↦ p j), v ∈ q.points := by
    rw [eq] at member
    obtain ⟨q,hq⟩ := mem_iUnion.mp ((current i).supported member)
    exact ⟨q.val,q.property,hq⟩
  refine ⟨⟨p,order,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i v hv
    obtain ⟨q,hq,mem⟩ := supported hv
    exact (hq.2 v mem).choose
  · intro i v hv
    obtain ⟨q,hq,mem⟩ := supported hv
    exact (hq.2 v mem).choose_spec
  · intro i
    rw [eq]
    exact (current i).row_injective
  · intro i
    rw [eq]
    exact (current i).label_injective
  · intro i
    rw [eq]
    exact (current i).spare
  · intro q i lt old roots
    rw [eq]
    exact (current i).meets q ⟨lt,fun v hv ↦ ⟨old v hv,roots v hv⟩⟩

namespace Forest

variable {row label}
variable {d : V → Index} {code : Request row label ↪ Index}
variable (F : Forest row label d code)

def visit (m : ℕ) (v : V) : Set Index := {i | v ∈ F.parents i ∧ m ≤ label v}

private theorem late_visits (q : Request row label) (m : ℕ)
    (root : ∀ v ∈ q.points, Root row label F.parents v)
    (high : ∀ v ∈ q.points, m ≤ label v) :
    ∃ b : Index, Ioi b ⊆ ⋃ v : q.points, F.visit m v.val := by
  obtain ⟨b,hb⟩ := (countable_iff_bdd (d '' q.points)).mp (q.countable.image d)
  refine ⟨max b (code q),fun i hi ↦ ?_⟩
  obtain ⟨v,vp,vq⟩ := F.meets q i ((le_max_right _ _).trans_lt hi)
    (fun v hv ↦ ((hb (mem_image_of_mem d hv)).trans (le_max_left _ _)).trans_lt hi) root
  exact mem_iUnion.mpr ⟨⟨v,vq⟩,vp,high v vq⟩

private theorem select_bad (W : Set V) (m : ℕ)
    (ex : ∀ b : Index, ∀ N : ℕ, ∃ v ∈ W, b < row v ∧ N ≤ label v) :
    ∃ q : Request row label, q.points ⊆ W ∧ ∀ v ∈ q.points, m ≤ label v := by
  classical
  let start : Index := Ordinal.ToType.mk ⟨0,omega0_lt_omega_one.pos⟩
  let next (v : V) := (ex (row v) (max m (label v + 1))).choose
  let f : ℕ → V := Nat.rec (ex start m).choose (fun _ v ↦ next v)
  have first := (ex start m).choose_spec
  have step (n : ℕ) := (ex (row (f n)) (max m (label (f n) + 1))).choose_spec
  have rows : StrictMono (row ∘ f) := strictMono_nat_of_lt_succ fun n ↦ (step n).2.1
  have labels : StrictMono (label ∘ f) := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le ((le_max_right _ _).trans (step n).2.2)
  have injective : Function.Injective f := fun _ _ eq ↦ rows.injective (congrArg row eq)
  refine ⟨⟨range f,countable_range _,infinite_range_of_injective injective,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    exact congrArg f (rows.injective eq)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    exact congrArg f (labels.injective eq)
  · rintro _ ⟨i,rfl⟩
    cases i with
    | zero => exact first.1
    | succ n => exact (step n).1
  · rintro _ ⟨i,rfl⟩
    cases i with
    | zero => exact first.2.2
    | succ n => exact (le_max_left _ _).trans (step n).2.2

end Forest

/-- Both smallness notions used below are closed under countable unions
and contain every bounded subset of the row index. -/
structure RowIdeal (small : Set Index → Prop) : Prop where
  mono : ∀ {A B}, A ⊆ B → small B → small A
  bounded : ∀ {A}, BddAbove A → small A
  union : ∀ {A B}, small A → small B → small (A ∪ B)
  countable_union : ∀ {ι : Type} [Countable ι] (A : ι → Set Index),
    (∀ i, small (A i)) → small (⋃ i, A i)

theorem bounded_ideal : RowIdeal (BddAbove : Set Index → Prop) where
  mono := fun sub h ↦ h.mono sub
  bounded := id
  union := BddAbove.union
  countable_union _ h := (countable_iff_bdd _).mp
    (countable_iUnion (fun i ↦ (countable_iff_bdd _).mpr (h i)))

private theorem index_cof : Order.cof Index ≠ ℵ₀ := by
  change Order.cof (ω₁ : Ordinal.{0}).ToType ≠ ℵ₀
  rw [cof_toType,Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one.ne'

theorem nonstationary_ideal : RowIdeal (fun A ↦ ¬ IsStationary A) where
  mono := fun sub h sta ↦ h (sta.mono sub)
  bounded := fun h sta ↦ stationary_uncountable sta ((countable_iff_bdd _).mpr h)
  union := fun hA hB sta ↦ ((isStationary_union_iff index_cof).mp sta).elim hA hB
  countable_union _ h sta :=
    let ⟨i,hi⟩ := (isStationary_iUnion_iff_of_countable index_cof).mp sta
    h i hi

namespace Forest

variable {row label}
variable {d : V → Index} {code : Request row label ↪ Index}
variable (F : Forest row label d code)

/-- Uniform tail richness for every destination set positive for the row
ideal, even when the source rows are chosen independently of that set. -/
theorem uniform_visits (small : Set Index → Prop) (ideal : RowIdeal small)
    (E : Set Index) (positive : ¬ small E) (m : ℕ) :
    ∃ b : Index, ∃ N : ℕ, ∀ v, b < row v → N ≤ label v →
      Root row label F.parents v → ¬ small (E ∩ F.visit m v) := by
  classical
  by_contra! fail
  let W : Set V := {v | Root row label F.parents v ∧ small (E ∩ F.visit m v)}
  have ex (b : Index) (N : ℕ) : ∃ v ∈ W, b < row v ∧ N ≤ label v := by
    obtain ⟨v,r,h,root,weak⟩ := fail b N
    exact ⟨v,⟨root,weak⟩,r,h⟩
  obtain ⟨q,sub,hi⟩ := select_bad (row := row) (label := label) W m ex
  obtain ⟨b,late⟩ := F.late_visits q m (fun v h ↦ (sub h).1) hi
  let : Countable q.points := q.countable.to_subtype
  apply positive
  apply ideal.mono ?_ (ideal.union (ideal.bounded (bddAbove_Iic (a := b)))
    (ideal.countable_union (fun v : q.points ↦ E ∩ F.visit m v.val)
      (fun v ↦ (sub v.property).2)))
  intro i mem
  by_cases bounded : i ≤ b
  · exact Or.inl bounded
  · obtain ⟨v,vm⟩ := mem_iUnion.mp (late (lt_of_not_ge bounded))
    exact Or.inr (mem_iUnion.mpr ⟨v,mem,vm⟩)

def arrow (v w : V) : Prop := v ∈ F.parents (row w) ∧ label v = label w

theorem one_contact (i j : Index) :
    {v | row v = i ∧ ∃ w, row w = j ∧ F.arrow v w}.Subsingleton := by
  rintro v ⟨r, a, ar, av, _⟩ w ⟨s, b, br, bw, _⟩
  rw [ar] at av
  rw [br] at bw
  exact F.row_injective j av bw (r.trans s.symm)

private theorem arrow_root {v w} (e : F.arrow v w) : Root row label F.parents v :=
  F.roots e.1

private theorem arrow_not_root {v w} (e : F.arrow v w) : ¬ Root row label F.parents w :=
  fun h ↦ h v e.1 e.2

def graph : SimpleGraph V where
  Adj v w := F.arrow v w ∨ F.arrow w v
  symm := ⟨fun _ _ e ↦ e.symm⟩
  loopless := ⟨fun _ e ↦ e.elim (fun e ↦ F.arrow_not_root e (F.arrow_root e))
    (fun e ↦ F.arrow_not_root e (F.arrow_root e))⟩

theorem roots_independent : GraphIndependent F.graph {v | Root row label F.parents v} := by
  intro v w hv hw e
  exact e.elim (fun a ↦ F.arrow_not_root a hw) (fun a ↦ F.arrow_not_root a hv)

theorem rayless : Rayless F.graph := by
  rintro ⟨f,injective,edge⟩
  have same_parent {a b c} (e : F.arrow a b) (f : F.arrow c b) : a = c :=
    F.label_injective (row b) e.1 f.1 (e.2.trans f.2.symm)
  have middle : F.arrow (f 1) (f 2) ∨ F.arrow (f 2) (f 1) := edge 1
  rcases middle with a | a
  · have third : F.arrow (f 2) (f 3) ∨ F.arrow (f 3) (f 2) := edge 2
    rcases third with b | b
    · exact F.arrow_not_root a (F.arrow_root b)
    · exact (by decide : (1 : ℕ) ≠ 3) (injective (same_parent a b))
  · have first : F.arrow (f 0) (f 1) ∨ F.arrow (f 1) (f 0) := edge 0
    rcases first with b | b
    · exact (by decide : (2 : ℕ) ≠ 0) (injective (same_parent a b))
    · exact F.arrow_not_root a (F.arrow_root b)

theorem spare_above (i : Index) (m : ℕ) : ∃ n ≥ m, n ∉ label '' F.parents i := by
  obtain ⟨n,free,ge⟩ := ((F.spare i).sdiff (finite_Iio m)).nonempty
  exact ⟨n,le_of_not_gt ge,free⟩

section Rank

variable [LinearOrder V] [WellFoundedLT V]
variable (R : DescendantRank.Array V) {codeR : Request R.row label ↪ Index}
variable (FR : Forest R.row label d codeR)

def rowClass (i : Index) (n : ℕ) : Set V := {v | R.row v = i ∧ label v = n}

def closedCone (v : V) : Set V := {w | w = v ∨ FR.arrow v w}

private theorem root_of_free {i : Index} {n : ℕ} {v : V}
    (free : n ∉ label '' FR.parents i) (member : v ∈ rowClass (label := label) R i n) :
    Root R.row label FR.parents v := by
  intro w parent eq
  exact free ⟨w,member.1 ▸ parent,eq.trans member.2⟩

/-- Even simultaneous thinning of each separate class can leave the color
test permanently obstructed. -/
theorem no_stationary_color_escape {T : Type} (color : V → T) (X : Set V) (E : Set Index)
    (stationary : IsStationary E) (m : ℕ)
    (retains : ∀ i ∈ E, ∀ n ≥ m, R.rank (X ∩ rowClass (label := label) R i n) i m)
    (colors : ∀ i ∈ E, ∀ n t, ∃ v ∈ X ∩ rowClass (label := label) R i n, color v = t) :
    ∃ b : Index, ∀ i ∈ E, b < i → ∀ t, IsStationary {j ∈ E | i < j ∧ ∃ v ∈ X,
      R.row v = i ∧ color v = t ∧ R.rank (X ∩ closedCone R FR v) j m} := by
  obtain ⟨b,N,uniform⟩ := FR.uniform_visits _ nonstationary_ideal E (not_not.mpr stationary) m
  refine ⟨b,fun i ei bi t ↦ ?_⟩
  obtain ⟨n,Nn,free⟩ := FR.spare_above i N
  obtain ⟨v,⟨xv,cv⟩,tv⟩ := colors i ei n t
  have root := FR.root_of_free R free cv
  obtain ⟨vi,vn⟩ := cv
  have sta : IsStationary (E ∩ FR.visit m v) :=
    not_not.mp (uniform v (vi.symm ▸ bi) (vn.symm ▸ Nn) root)
  apply sta.mono
  rintro j ⟨ej,pv,mv⟩
  have lt : i < j := vi ▸ (FR.ordered v).trans_lt (FR.earlier pv)
  refine ⟨ej,lt,v,xv,vi,tv,R.rank_mono ?_ (retains j ej (label v) mv)⟩
  rintro w ⟨xw,jw,eq⟩
  refine ⟨xw,Or.inr ⟨?_,eq.symm⟩⟩
  rw [jw]
  exact pv

/-- The same retained classes give a full antichain through the roots. -/
theorem full_roots (X : Set V) (E : Set Index) (many : ¬ E.Countable)
    (retains : ∀ i ∈ E, ∀ m n, m ≤ n →
      R.rank (X ∩ rowClass (label := label) R i n) i m) :
    ∃ A ⊆ X, GraphIndependent FR.graph A ∧
      inheritedType A = Adaptive.threshold := by
  let A : Set V := {v ∈ X | Root R.row label FR.parents v}
  refine ⟨A,fun _ h ↦ h.1,fun _ _ h k ↦ FR.roots_independent h.2 k.2,?_⟩
  apply R.full_of_many_rows A (fun countable ↦ many (countable.mono ?_))
  intro i ei
  apply (R.full_iff A i).mpr
  intro m
  obtain ⟨n,mn,free⟩ := FR.spare_above i m
  exact R.rank_mono (fun _ h ↦ ⟨h.1,FR.root_of_free R free h.2⟩) (retains i ei m n mn)

end Rank

end Forest

end

end Erdos601.StationaryColors

#print axioms Erdos601.StationaryColors.batch
#print axioms Erdos601.StationaryColors.code_exists
#print axioms Erdos601.StationaryColors.forest
#print axioms Erdos601.StationaryColors.Forest.uniform_visits
#print axioms Erdos601.StationaryColors.Forest.one_contact
#print axioms Erdos601.StationaryColors.Forest.rayless
#print axioms Erdos601.StationaryColors.Forest.no_stationary_color_escape
#print axioms Erdos601.StationaryColors.Forest.full_roots
