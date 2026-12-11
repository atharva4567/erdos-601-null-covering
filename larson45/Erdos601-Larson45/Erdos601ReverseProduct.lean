import Erdos601LabelSeparation
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Prod.Lex
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.WellFounded

/-! Transfer from the reverse-column relation using finite-rank cones.
The ordered-forest normalization and the ordinal block construction are
proved in the research notes. -/
namespace Erdos601.ReverseProduct

open Set Ordinal Order Adaptive Patterns CohenRows DescendantRank.Array
open VertexCover (cone)
open scoped Ordinal Cardinal
noncomputable section

abbrev Columns := Index × ℕ

/-- Infinitely many members in each of uncountably many reverse columns. -/
def StronglyCofinal (A : Set Columns) : Prop :=
  ¬ {i : Index | {n : ℕ | (i,n) ∈ A}.Infinite}.Countable

def Positive : Prop :=
  ∀ G : SimpleGraph Columns, Rayless G → ∃ A, GraphIndependent G A ∧ StronglyCofinal A

abbrev OrderedColumns := Index ×ₗ ℕᵒᵈ

private def toOrdered : Columns ≃ OrderedColumns where
  toFun x := toLex (x.1, OrderDual.toDual x.2)
  invFun x := ((ofLex x).1, OrderDual.ofDual (ofLex x).2)
  left_inv x := by cases x; rfl
  right_inv x := by cases ofLex x; rfl

private theorem ordered_lt {x y : Columns} :
    toOrdered x < toOrdered y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ y.2 < x.2 := by
  change toLex (x.1, OrderDual.toDual x.2) < toLex (y.1, OrderDual.toDual y.2) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  rfl

/-- An infinite slice in uncountably many old columns is equivalent to
containing a copy of the actual reverse product. -/
theorem stronglyCofinal_iff_orderEmbedding (A : Set Columns) :
    StronglyCofinal A ↔ ∃ e : OrderedColumns ↪o OrderedColumns,
      ∀ x, toOrdered.symm (e x) ∈ A := by
  classical
  constructor
  · intro many
    let U : Set Index := {i | {n : ℕ | (i,n) ∈ A}.Infinite}
    have typeAll : typeLT (univ : Set Index) = ω₁ :=
      OrderIso.Set.univ.ordinalType_congr.trans (type_toType _)
    have typeU : typeLT U = ω₁ :=
      type_eq_omega_one_of_not_countable U univ (subset_univ _) typeAll many
    let col : Index ≃o U := OrderIso.ofRelIsoLT
      (Ordinal.type_eq.mp ((type_toType _).trans typeU.symm)).some
    let line (i : Index) : Set ℕ := {n | ((col i).val,n) ∈ A}
    let inside (i : Index) : ℕ ≃o line i := by
      let _ : Infinite (line i) := infinite_coe_iff.mpr (col i).property
      exact Nat.Subtype.orderIsoOfNat (line i)
    let send (x : Columns) : Columns := ((col x.1).val, (inside x.1 x.2).val)
    have increasing : StrictMono (toOrdered ∘ send ∘ toOrdered.symm) := by
      intro x y lt
      have compare := ordered_lt.mp (show toOrdered (toOrdered.symm x) <
          toOrdered (toOrdered.symm y) by simpa)
      apply ordered_lt.mpr
      rcases compare with left | ⟨eq, right⟩
      · exact Or.inl (col.strictMono left)
      · refine Or.inr ⟨congrArg (fun i ↦ (col i).val) eq, ?_⟩
        change (inside (toOrdered.symm y).1 (toOrdered.symm y).2).val <
          (inside (toOrdered.symm x).1 (toOrdered.symm x).2).val
        rw [eq]
        exact (inside (toOrdered.symm y).1).strictMono right
    exact ⟨OrderEmbedding.ofStrictMono _ increasing, fun x ↦ by
      change toOrdered.symm (toOrdered (send (toOrdered.symm x))) ∈ A
      rw [Equiv.symm_apply_apply]
      exact (inside (toOrdered.symm x).1 (toOrdered.symm x).2).property⟩
  · rintro ⟨e, inA⟩
    let f (i : Index) (n : ℕ) : Columns := toOrdered.symm (e (toOrdered (i,n)))
    have compare {i j : Index} {n m : ℕ} (lt : (i < j) ∨ (i = j ∧ m < n)) :
        (f i n).1 < (f j m).1 ∨ (f i n).1 = (f j m).1 ∧ (f j m).2 < (f i n).2 := by
      apply ordered_lt.mp
      simpa [f] using e.strictMono (ordered_lt.mpr lt)
    have decreasing (i : Index) : Antitone (fun n ↦ (f i n).1) := by
      intro n m le
      rcases le.eq_or_lt with rfl | lt
      · exact le_rfl
      · exact (compare (i := i) (j := i) (Or.inr ⟨rfl,lt⟩)).elim
          (fun h ↦ h.le) (fun h ↦ h.1.le)
    have steady (i : Index) : ∃ N, ∀ n ≥ N, (f i n).1 = (f i N).1 := by
      obtain ⟨c,hc,least⟩ := wellFounded_lt.has_min
        (range fun n ↦ (f i n).1) (range_nonempty _)
      obtain ⟨N,rfl⟩ := hc
      refine ⟨N, fun n hn ↦ le_antisymm (decreasing i hn) ?_⟩
      exact le_of_not_gt (fun lt ↦ least _ (mem_range_self n) lt)
    choose N tail using steady
    let col (i : Index) := (f i (N i)).1
    let inside (i : Index) (n : ℕ) := (f i (N i+n)).2
    have same (i : Index) (n : ℕ) : (f i (N i+n)).1 = col i :=
      tail i _ (Nat.le_add_right _ _)
    have many (i : Index) : (range (inside i)).Infinite := by
      apply infinite_range_of_injective
      intro n m eq
      have point : f i (N i+n) = f i (N i+m) :=
        Prod.ext ((same i n).trans (same i m).symm) eq
      have inj := toOrdered.injective (e.injective (toOrdered.symm.injective point))
      exact Nat.add_left_cancel (congrArg Prod.snd inj)
    have distinct : StrictMono col := by
      intro i j lt
      have cmp (n : ℕ) := compare (n := N i) (m := N j+n) (Or.inl lt)
      rcases cmp 0 with left | ⟨eq, _⟩
      · exact left.trans_le (same j 0).le
      · have equal : col i = col j := eq.trans (same j 0)
        exfalso
        apply many j
        apply (finite_Iio (f i (N i)).2).subset
        rintro k ⟨n, rfl⟩
        rcases cmp n with left | ⟨_, right⟩
        · exact False.elim (left.ne (equal.trans (same j n).symm))
        · exact right
    intro small
    apply index_uncountable
    apply (small.preimage distinct.injective).mono
    intro i _
    change {n : ℕ | (col i,n) ∈ A}.Infinite
    apply (many i).mono
    rintro n ⟨k,rfl⟩
    have mem : f i (N i+k) ∈ A := inA _
    change (col i, inside i k) ∈ A
    rwa [show f i (N i+k) = (col i, inside i k) from Prod.ext (same i k) rfl] at mem

/-- The same positive relation stated on the lexicographic reverse product. -/
def OrderedPositive : Prop :=
  ∀ G : SimpleGraph OrderedColumns, Rayless G →
    ∃ e : OrderedColumns ↪o OrderedColumns, GraphIndependent G (range e)

theorem positive_iff_orderedPositive : Positive ↔ OrderedPositive := by
  constructor
  · intro pos G ray
    have ray' : Rayless (G.comap toOrdered) := by
      rintro ⟨f, inj, path⟩
      exact ray ⟨toOrdered ∘ f, toOrdered.injective.comp inj, path⟩
    obtain ⟨A, ind, many⟩ := pos _ ray'
    obtain ⟨e, mem⟩ := (stronglyCofinal_iff_orderEmbedding A).mp many
    refine ⟨e, ?_⟩
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ edge
    exact ind (mem x) (mem y) (by simpa using edge)
  · intro pos G ray
    have ray' : Rayless (G.comap toOrdered.symm) := by
      rintro ⟨f, inj, path⟩
      exact ray ⟨toOrdered.symm ∘ f, toOrdered.symm.injective.comp inj, path⟩
    obtain ⟨e, ind⟩ := pos _ ray'
    let A := range (toOrdered.symm ∘ e)
    refine ⟨A, ?_, (stronglyCofinal_iff_orderEmbedding A).mpr ⟨e, fun x ↦ ⟨x,rfl⟩⟩⟩
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ edge
    exact ind (mem_range_self x) (mem_range_self y) edge

variable {V : Type}

private theorem prefix_le {p q r : List V} (hp : p <+: r) (hq : q <+: r)
    (h : p.length ≤ q.length) : p <+: q := by
  rw [List.prefix_iff_eq_take] at hp hq
  rw [hp,hq]
  exact List.take_prefix_take_left h

theorem descent_wf (p : V → List V) (inj : Function.Injective p)
    (ray : Rayless (pathComparability p)) : WellFounded (fun x y ↦ PathAncestor p y x) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨?_⟩
  rintro ⟨f,hf⟩
  have strict : StrictMono (fun n ↦ (p (f n)).length) :=
    strictMono_nat_of_lt_succ fun n ↦ (hf n).length_lt inj
  exact ray ⟨f,fun _ _ he ↦ strict.injective (congrArg (fun v ↦ (p v).length) he),
    fun n ↦ Or.inl (hf n)⟩

section Rank

variable [LinearOrder V] [WellFoundedLT V]
variable (R : DescendantRank.Array V) (p : V → List V)

theorem deepest_cone (inj : Function.Injective p) (ray : Rayless (pathComparability p))
    (i : Index) (m : ℕ) {root : V} (large : R.rank (cone p root) i m) :
    ∃ c ∈ cone p root, R.rank (cone p c) i m ∧
      ∀ w, PathAncestor p c w → ¬ R.rank (cone p w) i m := by
  let good : Set V := {v ∈ cone p root | R.rank (cone p v) i m}
  obtain ⟨c,hc,lowest⟩ := (descent_wf p inj ray).has_min good
    ⟨root,List.prefix_rfl,large⟩
  exact ⟨c,hc.1,hc.2,fun w down hit ↦ lowest w ⟨hc.1.trans down.1,hit⟩ down⟩

theorem rank_countable_union {ι : Type} [Countable ι] (A : ι → Set V) (i : Index) (m : ℕ)
    (large : R.rank (⋃ a, A a) i m) : ∃ a, R.rank (A a) i m := by
  have parts : R.part (⋃ a, A a) i = ⋃ a, R.part (A a) i := by
    ext v
    simp [part]
  change Hit (cell (R.column i)) (m+1) (R.part (⋃ a, A a) i) at large
  rw [parts] at large
  exact hit_cover _ _ _ large

theorem rank_lower {A : Set V} {i : Index} {m n : ℕ} (le : m ≤ n)
    (large : R.rank A i n) : R.rank A i m := by
  intro small
  apply large
  apply small.mono
  intro j hj
  apply (power_iff _ _).mpr
  exact (pow_right_monotone (one_lt_omega0.trans omega0_lt_omega_one).le
    (Nat.succ_le_succ le)).trans ((power_iff _ _).mp hj)

private structure RankTag (roots : ℕ → V) (i : Index) where
  root : ℕ
  exponent : ℕ
  vertex : V
  inside : vertex ∈ cone p (roots root)
  hit : R.rank (cone p vertex) i exponent
  minimal : ∀ w, PathAncestor p vertex w → ¬ R.rank (cone p w) i exponent

/-- The countable-component normalization gives distinct minimal cones
at arbitrarily high ranks in every row. -/
theorem tags_from_roots (inj : Function.Injective p) (ray : Rayless (pathComparability p))
    (roots : ℕ → V) (cover : ∀ x, ∃ k, x ∈ cone p (roots k))
    (disjoint : ∀ k l, k ≠ l → Disjoint (cone p (roots k)) (cone p (roots l)))
    (proper : ∀ i k, ∃ m, ¬ R.rank (cone p (roots k)) i m)
    (full : ∀ i, i ∈ R.fullRows Set.univ) :
    ∃ tag : Index → ℕ → V, ∃ exp : Index → ℕ → ℕ,
      (∀ i n, n ≤ exp i n) ∧ (∀ i, Function.Injective (tag i)) ∧
      (∀ i, StrictMono (exp i)) ∧ (∀ i n, R.rank (cone p (tag i n)) i (exp i n)) ∧
      ∀ i n w, PathAncestor p (tag i n) w → ¬ R.rank (cone p w) i (exp i n) := by
  classical
  have union : (⋃ k, cone p (roots k)) = Set.univ := by
    exact eq_univ_of_forall fun x ↦ mem_iUnion.mpr (cover x)
  have localChoice (i : Index) (N : ℕ) (U : Set ℕ) (finite : U.Finite) :
      ∃ t : RankTag R p roots i, N ≤ t.exponent ∧ t.root ∉ U := by
    let m (k : ℕ) := (proper i k).choose
    obtain ⟨b,hb⟩ := (finite.image m).bddAbove
    let r := max N b
    have hit : R.rank (⋃ k, cone p (roots k)) i r :=
      union.symm ▸ (R.full_iff Set.univ i).mp (full i) r
    obtain ⟨k,rk⟩ := rank_countable_union R (fun k ↦ cone p (roots k)) i r hit
    have new : k ∉ U := by
      intro old
      exact (proper i k).choose_spec (rank_lower R
        ((hb (mem_image_of_mem m old)).trans (le_max_right N b)) rk)
    obtain ⟨c,inside,big,low⟩ := deepest_cone R p inj ray i r rk
    exact ⟨⟨k,r,c,inside,big,low⟩,le_max_left N b,new⟩
  have perRow (i : Index) : ∃ t : ℕ → RankTag R p roots i,
      (∀ n, n ≤ (t n).exponent) ∧ StrictMono (fun n ↦ (t n).exponent) ∧
      Function.Injective (fun n ↦ (t n).root) := by
    have next (n : ℕ) (prev : ∀ j : ℕ, j < n → RankTag R p roots i) :
        ∃ t : RankTag R p roots i, n ≤ t.exponent ∧ ∀ j (h : j < n),
          (prev j h).exponent < t.exponent ∧ (prev j h).root ≠ t.root := by
      let u (j : Iio n) := prev j.val j.property
      let _ := (finite_Iio n).to_subtype
      obtain ⟨b,hb⟩ := (finite_range fun j ↦ (u j).exponent).bddAbove
      obtain ⟨t,big,new⟩ := localChoice i (max n (b+1)) (range fun j ↦ (u j).root)
        (finite_range _)
      refine ⟨t,(le_max_left _ _).trans big,fun j lt ↦ ⟨?_,?_⟩⟩
      · exact ((hb (mem_range_self (⟨j,lt⟩ : Iio n))).trans_lt (Nat.lt_succ_self _)).trans_le
          ((le_max_right _ _).trans big)
      · exact fun eq ↦ new ⟨⟨j,lt⟩,eq⟩
    let t (n : ℕ) : RankTag R p roots i := Nat.strongRecOn n (fun j prev ↦ (next j prev).choose)
    have spec (n : ℕ) : n ≤ (t n).exponent ∧ ∀ j < n,
        (t j).exponent < (t n).exponent ∧ (t j).root ≠ (t n).root := by
      have eq : t n = (next n (fun j _ ↦ t j)).choose := Nat.strongRecOn_eq _ _
      rw [eq]
      exact (next n (fun j _ ↦ t j)).choose_spec
    refine ⟨t,fun n ↦ (spec n).1,fun a b lt ↦ ((spec b).2 a lt).1,?_⟩
    intro a b eq
    rcases lt_trichotomy a b with lt | same | gt
    · exact False.elim (((spec b).2 a lt).2 eq)
    · exact same
    · exact False.elim (((spec a).2 b gt).2 eq.symm)
  choose t ge increasing distinct using perRow
  refine ⟨fun i n ↦ (t i n).vertex,fun i n ↦ (t i n).exponent,ge,?_,increasing,?_,?_⟩
  · intro i a b eq
    change (t i a).vertex = (t i b).vertex at eq
    by_contra ne
    exact disjoint_left.mp (disjoint _ _ ((distinct i).ne ne))
      (t i a).inside (eq.symm ▸ (t i b).inside)
  · exact fun i n ↦ (t i n).hit
  · exact fun i n ↦ (t i n).minimal

private theorem rank_of_avoiding {A D : Set V} {i : Index} {n : ℕ}
    (hit : R.rank A i n) (small : ¬ R.rank D i n) : R.rank (A \ D) i n := by
  classical
  let pool (b : Bool) := if b then (A \ D) else D
  have cover : A ⊆ ⋃ b, pool b := by
    intro x hx
    by_cases xd : x ∈ D
    · exact mem_iUnion.mpr ⟨false,by simpa [pool]⟩
    · exact mem_iUnion.mpr ⟨true,by simp [pool,hx,xd]⟩
  obtain ⟨t,hit'⟩ := rank_countable_union R pool i n (R.rank_mono cover hit)
  cases t with
  | false => exact (small (by simpa [pool] using hit')).elim
  | true => simpa [pool] using hit'

private theorem rank_not_countable {A : Set V} (small : A.Countable) (i : Index) (n : ℕ) :
    ¬ R.rank A i n := by
  have count : (R.part A i).Countable := by
    exact (small.preimage Subtype.val_injective).mono fun _ h ↦ h
  let _ := count.to_subtype
  intro big
  apply big
  let f : R.part A i → Index := fun x ↦ R.column i x.val
  apply (countable_range f).mono
  intro j hj
  obtain ⟨x,hx⟩ : (R.part A i ∩ cell (R.column i) j).Nonempty := by
    have hm : 0 < inheritedType (R.part A i ∩ cell (R.column i) j) :=
      lt_of_lt_of_le (pow_pos (zero_lt_one.trans (one_lt_omega0.trans omega0_lt_omega_one)) _)
        ((power_iff _ _).mp hj)
    apply (power_iff _ 0).mpr
    simpa using (one_le_iff_pos.mpr hm)
  exact ⟨⟨x,hx.1⟩,hx.2⟩

private theorem tail_uncountable (b : Index) : ¬ (Ioi b).Countable := by
  intro sm
  apply index_uncountable
  exact (((countable_iff_bdd _).mpr (bddAbove_Iic (a := b))).union sm).mono
    fun i _ ↦ le_or_gt i b

private def First (a b c : V) : Prop :=
  PathAncestor p a c ∧ p c <+: p b ∧ (p c).length = (p a).length + 1

omit [LinearOrder V] [WellFoundedLT V] in
private theorem first_exists (inj : Function.Injective p)
    (closed : ∀ b : V, ∀ l : List V, l <+: p b → l ≠ [] → ∃ c, p c = l)
    {a b : V} (above : PathAncestor p a b) : ∃ c, First p a b c := by
  let l := (p b).take ((p a).length + 1)
  have len : l.length = (p a).length + 1 := by
    simp [l,min_eq_left (Nat.succ_le_of_lt (above.length_lt inj))]
  have lp : l <+: p b := List.take_prefix _ _
  have ne : l ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at len
    omega
  obtain ⟨c,hc⟩ := closed b l lp ne
  have lc : (p c).length = (p a).length + 1 := hc ▸ len
  have cb : p c <+: p b := hc ▸ lp
  have ac : p a <+: p c := prefix_le above.1 cb (by omega)
  have diff : a ≠ c := fun eq ↦ by rw [← eq] at lc; omega
  exact ⟨c,⟨ac,diff⟩,cb,lc⟩

private theorem rank_independent (inj : Function.Injective p) (A : Set V) (i : Index) (m : ℕ)
    (large : R.rank A i m) :
    ∃ B ⊆ A, GraphIndependent (pathComparability p) B ∧ R.rank B i m := by
  let D (n : ℕ) := {x ∈ A | (p x).length = n}
  have eq : (⋃ n, D n) = A := by
    refine subset_antisymm ?_ ?_
    · intro x hx
      obtain ⟨_,h⟩ := mem_iUnion.mp hx
      exact h.1
    · exact fun x hx ↦ mem_iUnion.mpr ⟨(p x).length,hx,rfl⟩
  obtain ⟨n,hn⟩ := rank_countable_union R D i m (eq.symm ▸ large)
  refine ⟨D n,fun _ h ↦ h.1,?_,hn⟩
  intro x y hx hy edge
  have eq : (p x).length = (p y).length := hx.2.trans hy.2.symm
  exact edge.elim (fun e ↦ e.length_lt inj |>.ne eq) (fun e ↦ e.length_lt inj |>.ne eq.symm)

/-- A countable set of representatives cannot supply all high ranks on the
tail of a counterexample. Separate the child-cone labels simultaneously. -/
theorem countable_tags (inj : Function.Injective p)
    (closed : ∀ b : V, ∀ l : List V, l <+: p b → l ≠ [] → ∃ c, p c = l)
    (negative : VertexCover.negative p)
    (tag : Index → ℕ → V) (exp : Index → ℕ → ℕ) (ge : ∀ i n, n ≤ exp i n)
    (hit : ∀ i n, R.rank (cone p (tag i n)) i (exp i n))
    (minimal : ∀ i n w, PathAncestor p (tag i n) w → ¬ R.rank (cone p w) i (exp i n))
    (K : Set V) (countable : K.Countable) (b : Index) :
    ∃ i > b, {n | tag i n ∉ K}.Infinite := by
  classical
  by_contra! fail
  let branch (c x : V) := if h : PathAncestor p c x then (first_exists p inj closed h).choose else c
  have step (c x : V) (lt : PathAncestor p c x) : First p c x (branch c x) := by
    simp only [branch,dif_pos lt]
    exact (first_exists p inj closed lt).choose_spec
  let avoid (c : V) := branch c '' {x ∈ K | PathAncestor p c x}
  let Z (c : V) := cone p c \ (K ∪ ⋃ a : avoid c, cone p a.val)
  let U := ⋃ c : K, Z c.val
  have strict {c x} (hc : c ∈ K) (hx : x ∈ Z c) : PathAncestor p c x :=
    ⟨hx.1,fun h ↦ hx.2 (Or.inl (h ▸ hc))⟩
  have same {c d x y} (hc : c ∈ K) (hd : d ∈ K) (xz : x ∈ Z c) (yz : y ∈ Z d)
      (xy : p x <+: p y) : c = d := by
    by_contra ne
    have cx := strict hc xz
    have dy := strict hd yz
    obtain le | le := le_total (p c).length (p d).length
    · have cd : PathAncestor p c d := ⟨prefix_le (cx.1.trans xy) dy.1 le,ne⟩
      let a := branch c d
      have ha : a ∈ avoid c := ⟨d,⟨hd,cd⟩,rfl⟩
      have first := step c d cd
      have ax := prefix_le (first.2.1.trans dy.1) xy
        (first.2.2.trans_le (cx.length_lt inj))
      exact xz.2 (Or.inr (mem_iUnion.mpr ⟨⟨a,ha⟩,ax⟩))
    · have dc : PathAncestor p d c := ⟨prefix_le dy.1 (cx.1.trans xy) le,fun h ↦ ne h.symm⟩
      let a := branch d c
      have ha : a ∈ avoid d := ⟨c,⟨hc,dc⟩,rfl⟩
      exact yz.2 (Or.inr (mem_iUnion.mpr ⟨⟨a,ha⟩,((step d c dc).2.1.trans cx.1).trans xy⟩))
  let tagOf (x : V) := if h : x ∈ U then (mem_iUnion.mp h).choose.val else x
  have tagSpec {x : V} (hx : x ∈ U) : tagOf x ∈ K ∧ x ∈ Z (tagOf x) := by
    simp only [tagOf,dif_pos hx]
    exact ⟨(mem_iUnion.mp hx).choose.property,(mem_iUnion.mp hx).choose_spec⟩
  let label (x : V) := branch (tagOf x) x
  have compat {x y : V} (hx : x ∈ U) (hy : y ∈ U) (xy : p x <+: p y) : label x = label y := by
    obtain ⟨cx,xz⟩ := tagSpec hx
    obtain ⟨cy,yz⟩ := tagSpec hy
    have eq := same cx cy xz yz xy
    have fst := step _ _ (strict cx xz)
    have snd := step _ _ (strict cy yz)
    have len : (p (label x)).length = (p (label y)).length :=
      fst.2.2.trans ((congrArg (fun c ↦ (p c).length + 1) eq).trans snd.2.2.symm)
    exact inj ((prefix_le (fst.2.1.trans xy) snd.2.1 len.le).eq_of_length len)
  have coneJob {c x} (hc : c ∈ K) (hx : x ∈ Z c) : First p c x (label x) := by
    have xu : x ∈ U := mem_iUnion.mpr ⟨⟨c,hc⟩,hx⟩
    have eq : tagOf x = c := same (tagSpec xu).1 hc (tagSpec xu).2 hx List.prefix_rfl
    unfold label
    rw [eq]
    exact step c x (strict hc hx)
  let Jobs := {j : Columns | b < j.1 ∧ tag j.1 j.2 ∈ K}
  let code : Jobs ↪ Index := (Function.Embedding.subtype _).trans schedule.some.symm.toEmbedding
  let packets (j : Jobs) := Z (tag j.val.1 j.val.2)
  have packetRank (j : Jobs) : R.rank (packets j) j.val.1 (exp j.val.1 j.val.2) := by
    let i := j.val.1
    let n := j.val.2
    let c := tag i n
    have dCount : (avoid c).Countable := (countable.mono (fun x hx ↦ hx.1)).image (branch c)
    let _ := dCount.to_subtype
    have conesSmall : ¬ R.rank (⋃ a : avoid c, cone p a.val) i (exp i n) := by
      intro yes
      obtain ⟨a,pass⟩ := rank_countable_union R (fun a : avoid c ↦ cone p a.val) _ _ yes
      obtain ⟨w, hw, eq⟩ := a.property
      exact minimal i n a (eq ▸ (step c w hw.2).1) pass
    have full := rank_of_avoiding R (rank_of_avoiding R (hit i n) (rank_not_countable R countable i _))
      conesSmall
    exact R.rank_mono (fun v hv ↦ ⟨hv.1.1, fun bad ↦ bad.elim hv.1.2 hv.2⟩) full
  have singleLabel (j : Jobs) (l : V) :
      ¬ R.rank (packets j ∩ {x | label x = l}) j.val.1 (exp j.val.1 j.val.2) := by
    let A := packets j ∩ {x | label x = l}
    intro hitLabel
    change R.rank A j.val.1 (exp j.val.1 j.val.2) at hitLabel
    have nonempty : A.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro empty
      have small : A.Countable := empty.symm ▸ countable_empty
      exact rank_not_countable R small _ _ hitLabel
    obtain ⟨v,hv⟩ := nonempty
    have lower : PathAncestor p (tag j.val.1 j.val.2) l :=
      hv.2 ▸ (coneJob j.property.2 hv.1).1
    apply minimal j.val.1 j.val.2 l lower
    have sub : A ⊆ cone p l := by
      intro x hx
      exact hx.2 ▸ (coneJob j.property.2 hx.1).2.1
    exact R.rank_mono sub hitLabel
  obtain ⟨W,hW,disjoint⟩ := LabelSeparation.rank_separation code R label packets
    (fun j ↦ j.val.1) (fun j ↦ exp j.val.1 j.val.2) packetRank singleLabel
  choose Y sub independent keeps using fun j : Jobs ↦
    rank_independent R p inj _ _ _ (hW j).2
  let A := ⋃ j, Y j
  apply negative
  refine ⟨A, ?_, R.full_of_many_rows A ?_⟩
  · intro x y hx hy edge
    obtain ⟨j,hx⟩ := mem_iUnion.mp hx
    obtain ⟨k,hy⟩ := mem_iUnion.mp hy
    by_cases eq : j = k
    · subst k
      exact independent j hx hy edge
    · have xz := (hW j).1 (sub j hx)
      have yz := (hW k).1 (sub k hy)
      have xu : x ∈ U := mem_iUnion.mpr ⟨⟨tag j.val.1 j.val.2,j.property.2⟩,xz⟩
      have yu : y ∈ U := mem_iUnion.mpr ⟨⟨tag k.val.1 k.val.2,k.property.2⟩,yz⟩
      have sameLabel : label x = label y :=
        edge.elim (fun e ↦ compat xu yu e.1) (fun e ↦ (compat yu xu e.1).symm)
      exact disjoint_left.mp (disjoint j k eq) ⟨x,sub j hx,rfl⟩ ⟨y,sub k hy,sameLabel.symm⟩
  · intro small
    apply tail_uncountable b (small.mono ?_)
    intro i hi
    apply (R.full_iff A i).mpr
    intro m
    obtain ⟨n,hn⟩ := ((fail i hi).union (finite_Iio m)).exists_notMem
    have inside : tag i n ∈ K := by
      by_contra out
      exact hn (Or.inl out)
    let j : Jobs := ⟨(i,n),hi,inside⟩
    apply rank_lower R ((le_of_not_gt (fun k ↦ hn (Or.inr k))).trans (ge i n))
    exact R.rank_mono (fun x hx ↦ mem_iUnion.mpr ⟨j,hx⟩) (keeps j)

omit [LinearOrder V] [WellFoundedLT V] in
private theorem cones_anticomplete {a b x y : V}
    (ne : a ≠ b) (inc : ¬ (pathComparability p).Adj a b)
    (ax : x ∈ cone p a) (by' : y ∈ cone p b) :
    ¬ (pathComparability p).Adj x y := by
  intro edge
  have contradict {z : V} (ap : p a <+: p z) (bp : p b <+: p z) : False := by
    obtain lt | le := le_total (p a).length (p b).length
    · exact inc (Or.inl ⟨prefix_le ap bp lt,ne⟩)
    · exact inc (Or.inr ⟨prefix_le bp ap le,ne.symm⟩)
  exact edge.elim (fun e ↦ contradict (ax.trans e.1) by')
    (fun e ↦ contradict ax (by'.trans e.1))

/-- An injective assignment of cone representatives transfers the
reverse-column relation to the full threshold rank array. -/
theorem lift (P : Positive) (inj : Function.Injective p) (ray : Rayless (pathComparability p))
    (rowIndex : Index → Index) (distinct : Function.Injective rowIndex)
    (term : Columns → ℕ) (term_inj : ∀ j, Function.Injective fun n ↦ term (j,n))
    (tag : Columns ↪ V) (large : ∀ j, R.rank (cone p (tag j)) (rowIndex j.1) (term j)) :
    ∃ A, GraphIndependent (pathComparability p) A ∧ inheritedType A = Adaptive.threshold := by
  classical
  let H : SimpleGraph Columns :=
    { Adj := fun j k ↦ (pathComparability p).Adj (tag j) (tag k)
      symm := ⟨fun _ _ e ↦ e.symm⟩
      loopless := ⟨fun j ↦ (pathComparability p).loopless.irrefl (tag j)⟩ }
  have hH : Rayless H := by
    rintro ⟨f,hf,step⟩
    exact ray ⟨tag ∘ f,tag.injective.comp hf,step⟩
  obtain ⟨I,ind,many⟩ := P H hH
  choose B sub independent hit using fun j : Columns ↦
    rank_independent R p inj _ _ _ (large j)
  let A := ⋃ j ∈ I, B j
  refine ⟨A,?_,R.full_of_many_rows A ?_⟩
  · intro x y hx hy edge
    obtain ⟨j,hj,bx⟩ := mem_iUnion₂.mp hx
    obtain ⟨k,hk,by'⟩ := mem_iUnion₂.mp hy
    by_cases eq : j = k
    · subst k
      exact independent j bx by' edge
    · exact cones_anticomplete p (tag.injective.ne eq) (ind hj hk) (sub j bx) (sub k by') edge
  · let J := {j : Index | {n : ℕ | (j,n) ∈ I}.Infinite}
    have subRows : J ⊆ rowIndex ⁻¹' R.fullRows A := by
      intro j hj
      apply (R.full_iff A (rowIndex j)).mpr
      intro m
      have finite : {n : ℕ | term (j,n) < m}.Finite :=
        (finite_Iio m).preimage (term_inj j).injOn
      obtain ⟨n,hn,hm⟩ := (hj.sdiff finite).nonempty
      apply rank_lower R (le_of_not_gt hm)
      exact R.rank_mono (fun x hx ↦ mem_iUnion₂.mpr ⟨(j,n),hn,hx⟩) (hit (j,n))
    exact fun small ↦ many ((small.preimage distinct).mono subRows)

end Rank

/-- Disjoint infinitely many representatives in each of cofinally many rows,
using the ability to avoid each bounded set of rows and countable set of tags. -/
theorem choose_tags (tag : Index → ℕ → V) (different : ∀ i, Function.Injective (tag i))
    (fresh : ∀ (K : Set V), K.Countable → ∀ b : Index,
      ∃ i > b, {n | tag i n ∉ K}.Infinite) :
    ∃ rowIndex : Index → Index, StrictMono rowIndex ∧ ∃ term : Columns → ℕ,
      (∀ i, Function.Injective fun n ↦ term (i,n)) ∧
      Function.Injective fun j : Columns ↦ tag (rowIndex j.1) (term j) := by
  classical
  let Row := Index × (ℕ ↪ ℕ)
  have next (i : Index) (prev : ∀ j : Index, j < i → Row) :
      ∃ u : Row, ∀ j (h : j < i), (prev j h).1 < u.1 ∧
        ∀ n m, tag u.1 (u.2 n) ≠ tag (prev j h).1 ((prev j h).2 m) := by
    let _ := (past_countable i).to_subtype
    let old (j : Iio i) := prev j.val j.property
    let K := ⋃ j : Iio i, range (tag (old j).1 ∘ (old j).2)
    obtain ⟨b,hb⟩ := (countable_iff_bdd (range fun j : Iio i ↦ (old j).1)).mp (countable_range _)
    obtain ⟨k,bk,hk⟩ := fresh K (countable_iUnion fun _ ↦ countable_range _) b
    let _ := hk.to_subtype
    let e := Infinite.natEmbedding ↥{n | tag k n ∉ K}
    let g := e.trans (Function.Embedding.subtype _)
    refine ⟨(k,g),fun j h ↦ ⟨(hb (mem_range_self (⟨j,h⟩ : Iio i))).trans_lt bk,?_⟩⟩
    intro n m eq
    exact (e n).property (eq.symm ▸ mem_iUnion.mpr ⟨⟨j,h⟩,mem_range_self m⟩)
  let T : Index → Row := wellFounded_lt.fix (fun i prev ↦ (next i prev).choose)
  have spec (j : Index) : ∀ i < j, (T i).1 < (T j).1 ∧
      ∀ n m, tag (T j).1 ((T j).2 n) ≠ tag (T i).1 ((T i).2 m) := by
    have eq : T j = (next j (fun k _ ↦ T k)).choose := WellFounded.fix_eq _ _ _
    intro i h
    rw [eq]
    exact (next j (fun k _ ↦ T k)).choose_spec i h
  refine ⟨fun j ↦ (T j).1,fun _ _ h ↦ (spec _ _ h).1,
    fun j ↦ (T j.1).2 j.2,fun i ↦ (T i).2.injective,?_⟩
  rintro ⟨i,n⟩ ⟨j,m⟩ eq
  rcases lt_trichotomy i j with ij | rfl | ji
  · exact False.elim ((spec j i ij).2 m n eq.symm)
  · exact Prod.ext rfl ((T i).2.injective (different _ eq))
  · exact False.elim ((spec i j ji).2 n m eq)

/-- The transfer on an ordered forest with minimal rank witnesses in
each row. -/
theorem normalized_transfer [LinearOrder V] [WellFoundedLT V]
    (P : Positive) (R : DescendantRank.Array V) (p : V → List V) (inj : Function.Injective p)
    (closed : ∀ b : V, ∀ l : List V, l <+: p b → l ≠ [] → ∃ c, p c = l)
    (ray : Rayless (pathComparability p))
    (tag : Index → ℕ → V) (exp : Index → ℕ → ℕ) (ge : ∀ i n, n ≤ exp i n)
    (different : ∀ i, Function.Injective (tag i)) (exp_inj : ∀ i, Function.Injective (exp i))
    (hit : ∀ i n, R.rank (cone p (tag i n)) i (exp i n))
    (minimal : ∀ i n w, PathAncestor p (tag i n) w → ¬ R.rank (cone p w) i (exp i n)) :
    ∃ A, GraphIndependent (pathComparability p) A ∧ inheritedType A = Adaptive.threshold := by
  by_contra negative
  obtain ⟨rowIndex,strict,term,termInj,tagInj⟩ := choose_tags tag different
    (countable_tags R p inj closed negative tag exp ge hit minimal)
  exact negative (lift R p P inj ray rowIndex strict.injective
    (fun x ↦ exp (rowIndex x.1) (term x)) (fun i _ _ h ↦ termInj i (exp_inj (rowIndex i) h))
    ⟨fun x ↦ tag (rowIndex x.1) (term x),tagInj⟩
    (fun x ↦ hit (rowIndex x.1) (term x)))

theorem countable_component_transfer [LinearOrder V] [WellFoundedLT V]
    (P : Positive) (R : DescendantRank.Array V) (p : V → List V) (inj : Function.Injective p)
    (closed : ∀ b : V, ∀ l : List V, l <+: p b → l ≠ [] → ∃ c, p c = l)
    (ray : Rayless (pathComparability p))
    (roots : ℕ → V) (cover : ∀ x, ∃ k, x ∈ cone p (roots k))
    (disjoint : ∀ k l, k ≠ l → Disjoint (cone p (roots k)) (cone p (roots l)))
    (proper : ∀ i k, ∃ m, ¬ R.rank (cone p (roots k)) i m)
    (full : ∀ i, i ∈ R.fullRows Set.univ) :
    ∃ A, GraphIndependent (pathComparability p) A ∧ inheritedType A = Adaptive.threshold := by
  obtain ⟨tag,exp,ge,different,increasing,hit,minimal⟩ :=
    tags_from_roots R p inj ray roots cover disjoint proper full
  exact normalized_transfer P R p inj closed ray tag exp ge different
    (fun i ↦ (increasing i).injective) hit minimal

end
end Erdos601.ReverseProduct

#print axioms Erdos601.ReverseProduct.deepest_cone
#print axioms Erdos601.ReverseProduct.stronglyCofinal_iff_orderEmbedding
#print axioms Erdos601.ReverseProduct.positive_iff_orderedPositive
#print axioms Erdos601.ReverseProduct.tags_from_roots
#print axioms Erdos601.ReverseProduct.countable_tags
#print axioms Erdos601.ReverseProduct.choose_tags
#print axioms Erdos601.ReverseProduct.lift
#print axioms Erdos601.ReverseProduct.normalized_transfer
#print axioms Erdos601.ReverseProduct.countable_component_transfer
