import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

/-! Red/blue row colorings of an exact-pattern array.

* `antichain`: activate the red rows and keep, in each red row, only the
  classes whose contact-row support is entirely blue.  No retained point
  is a strict ancestor of another retained point.
* `retained_test`: a red row keeping classes of unboundedly many ranks
  passes every finite rank test (hence is full by `row_iff`).
* `dense_survive`, `dense_red`, `generic_good`: for pairwise disjoint
  finite supports, the Cohen requirements are dense and a coloring meeting
  them makes every red row keep unboundedly many ranks.
* `separate`, `defeat`: the combinatorial core of the CH adversary.  Given
  countably many infinite sets of earlier rows one can choose pairwise
  disjoint finite supports, the `n`-th meeting the first `n+1` sets; any
  coloring whose red set contains one of those sets then keeps only finitely
  many classes in that row.
-/
namespace Erdos601.RowColoring
open Set
variable {I V : Type*}

/-- Selected points: red row, and the support of its class is disjoint from
the red rows.  Every strict ancestor of a point lies in a row of the support
of that point's class. -/
theorem antichain (anc : V → V → Prop) (row : V → I) (cls : V → ℕ)
    (supp : I → ℕ → Set I)
    (contact : ∀ x y, anc y x → row y ∈ supp (row x) (cls x))
    (red : Set I) :
    ∀ x ∈ {x | row x ∈ red ∧ Disjoint (supp (row x) (cls x)) red},
    ∀ y ∈ {x | row x ∈ red ∧ Disjoint (supp (row x) (cls x)) red},
      ¬ anc y x := by
  rintro x ⟨-, hx⟩ y ⟨hy, -⟩ h
  exact disjoint_left.mp hx (contact x y h) hy

/-- If the retained ranks of a row are unbounded and the rank tests are
monotone in the set and antitone in the rank, the union of the retained
classes passes every rank test. -/
theorem retained_test (H : ℕ → Set V → Prop)
    (mono : ∀ n A B, A ⊆ B → H n A → H n B)
    (anti : ∀ n m A, m ≤ n → H n A → H m A)
    (P : ℕ → Set V) (pass : ∀ n, H n (P n)) (keep : Set ℕ)
    (unbounded : ∀ m, ∃ n ∈ keep, m ≤ n) :
    ∀ m, H m (⋃ n ∈ keep, P n) := by
  intro m
  obtain ⟨n, hn, le⟩ := unbounded m
  exact anti n m _ le (mono n _ _ (subset_biUnion_of_mem hn) (pass n))

/-- An infinite set of retained ranks is unbounded. -/
theorem unbounded_of_infinite (keep : Set ℕ) (h : keep.Infinite) :
    ∀ m, ∃ n ∈ keep, m ≤ n := by
  intro m
  obtain ⟨n, hn, lt⟩ := h.exists_gt m
  exact ⟨n, hn, lt.le⟩

/-- A finite set of decided rows meets only finitely many of pairwise
disjoint supports. -/
theorem escape (s : ℕ → Set I)
    (apart : ∀ a b, a ≠ b → Disjoint (s a) (s b))
    (D : Set I) (small : D.Finite) (m : ℕ) :
    ∃ n > m, Disjoint (s n) D := by
  have tiny (i : I) : {n | i ∈ s n}.Subsingleton := by
    intro a ha b hb
    by_contra ne
    exact disjoint_left.mp (apart a b ne) ha hb
  obtain ⟨n, hn⟩ := ((finite_Iic m).union
    (small.biUnion (fun i _ ↦ (tiny i).finite))).exists_notMem
  exact ⟨n, lt_of_not_ge (fun h ↦ hn (Or.inl h)),
    disjoint_left.mpr (fun i hi hd ↦ hn (Or.inr (mem_iUnion₂.mpr ⟨i, hd, hi⟩)))⟩

/-- A Cohen condition on row colors: a finite domain and its values
(`true` = red, `false` = blue). -/
structure Cond (I : Type*) where
  dom : Set I
  fin : dom.Finite
  val : I → Bool

/-- `q` extends `p`. -/
def Cond.le (q p : Cond I) : Prop := p.dom ⊆ q.dom ∧ ∀ i ∈ p.dom, q.val i = p.val i

/-- The requirement for row `j` and bound `m`: if `j` is decided red then
some class of rank above `m` has its whole support decided blue. -/
def Survive (s : I → ℕ → Set I) (j : I) (m : ℕ) (q : Cond I) : Prop :=
  j ∈ q.dom ∧ (q.val j = true →
    ∃ n > m, s j n ⊆ q.dom ∧ ∀ i ∈ s j n, q.val i = false)

/-- Density of the survival requirement, for pairwise disjoint finite
supports of row `j`.  No other property of the pattern system is used; if
the chosen support happened to contain `j`, then `j` is decided blue and the
requirement holds vacuously. -/
theorem dense_survive [DecidableEq I] (s : I → ℕ → Set I) (j : I) (m : ℕ)
    (fin : ∀ n, (s j n).Finite) (apart : ∀ a b, a ≠ b → Disjoint (s j a) (s j b))
    (p : Cond I) :
    ∃ q, Cond.le q p ∧ Survive s j m q := by
  classical
  obtain ⟨n, gt, dis⟩ := escape (s j) apart p.dom p.fin m
  refine ⟨⟨p.dom ∪ s j n ∪ {j}, (p.fin.union (fin n)).union (finite_singleton j),
    fun i ↦ if i ∈ s j n then false else if i ∈ p.dom then p.val i else true⟩,
    ⟨fun i hi ↦ Or.inl (Or.inl hi), fun i hi ↦ ?_⟩, Or.inr rfl, fun _ ↦ ?_⟩
  · have : i ∉ s j n := fun h ↦ disjoint_left.mp dis h hi
    simp [this, hi]
  · exact ⟨n, gt, fun i hi ↦ Or.inl (Or.inr hi), fun i hi ↦ by simp [hi]⟩

/-- Density of red rows above any bound, when no row is maximal. -/
theorem dense_red [LinearOrder I] [NoMaxOrder I] [DecidableEq I]
    (b : I) (p : Cond I) : ∃ q, Cond.le q p ∧ ∃ j > b, j ∈ q.dom ∧ q.val j = true := by
  classical
  have inf : (Ioi b).Infinite := Set.Ioi_infinite b
  obtain ⟨j, hj, out⟩ := (inf.sdiff p.fin).nonempty
  refine ⟨⟨p.dom ∪ {j}, p.fin.union (finite_singleton j),
    fun i ↦ if i = j then true else p.val i⟩,
    ⟨fun i hi ↦ Or.inl hi, fun i hi ↦ ?_⟩, j, hj, Or.inr rfl, by simp⟩
  have : i ≠ j := fun h ↦ out (h ▸ hi)
  simp [this]

/-- A total coloring `g` meets a set of conditions if it agrees with one of
them on that condition's domain. -/
def Meets (g : I → Bool) (𝒟 : Cond I → Prop) : Prop :=
  ∃ q, 𝒟 q ∧ ∀ i ∈ q.dom, g i = q.val i

/-- A coloring meeting all the survival and red requirements makes red rows
unbounded and makes every red row keep classes of unbounded rank whose
supports are entirely blue. -/
theorem generic_good [LinearOrder I] (s : I → ℕ → Set I) (g : I → Bool)
    (hs : ∀ j m, Meets g (Survive s j m))
    (hr : ∀ b, Meets g (fun q ↦ ∃ j > b, j ∈ q.dom ∧ q.val j = true)) :
    (∀ b, ∃ j > b, g j = true) ∧
    ∀ j, g j = true → ∀ m, ∃ n > m, ∀ i ∈ s j n, g i = false := by
  refine ⟨fun b ↦ ?_, fun j hj m ↦ ?_⟩
  · obtain ⟨q, ⟨j, gt, hd, hv⟩, ag⟩ := hr b
    exact ⟨j, gt, (ag j hd).trans hv⟩
  · obtain ⟨q, ⟨hd, imp⟩, ag⟩ := hs j m
    obtain ⟨n, gt, sub, blue⟩ := imp ((ag j hd).symm.trans hj)
    exact ⟨n, gt, fun i hi ↦ (ag i (sub hi)).trans (blue i hi)⟩

/-- The CH adversary, combinatorial core: countably many infinite sets of
earlier rows (coded in `ℕ`) admit pairwise disjoint finite supports, the
`n`-th meeting each of the first `n+1` sets. -/
theorem separate (B : ℕ → Set ℕ) (inf : ∀ k, (B k).Infinite) :
    ∃ s : ℕ → Finset ℕ, (∀ a b, a ≠ b → Disjoint (s a : Set ℕ) (s b)) ∧
      ∀ n, ∀ k ≤ n, ∃ x ∈ s n, x ∈ B k := by
  classical
  let e : ℕ → ℕ → ℕ := fun t k ↦ ((inf k).exists_gt t).choose
  have he (t k : ℕ) : e t k ∈ B k ∧ t < e t k := ((inf k).exists_gt t).choose_spec
  let M : ℕ → ℕ := fun n ↦ Nat.rec 0
    (fun n Mn ↦ (Finset.range (n + 1)).sup (fun k ↦ e Mn k) + 1) n
  have Msucc (n : ℕ) :
      M (n + 1) = (Finset.range (n + 1)).sup (fun k ↦ e (M n) k) + 1 := rfl
  let s : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).image (fun k ↦ e (M n) k)
  have inside (n x : ℕ) (hx : x ∈ s n) : M n < x ∧ x < M (n + 1) := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨(he _ _).2, ?_⟩
    rw [Msucc]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k ↦ e (M n) k) hk)
  have step (n : ℕ) : M n < M (n + 1) := by
    have h0 : e (M n) 0 ∈ s n := Finset.mem_image.mpr ⟨0, by simp, rfl⟩
    exact (inside n _ h0).1.trans (inside n _ h0).2
  have mono : StrictMono M := strictMono_nat_of_lt_succ step
  have lt_of (a b : ℕ) (ab : a < b) (x y : ℕ) (hx : x ∈ s a) (hy : y ∈ s b) : x < y :=
    (inside a x hx).2.trans_le ((mono.monotone (Nat.succ_le_of_lt ab)).trans
      (inside b y hy).1.le)
  refine ⟨s, fun a b ne ↦ ?_, fun n k hk ↦
    ⟨e (M n) k, Finset.mem_image.mpr ⟨k, by simp; omega, rfl⟩, (he _ _).1⟩⟩
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne ne with ab | ba
  · exact lt_irrefl x (lt_of a b ab x x hx hy)
  · exact lt_irrefl x (lt_of b a ba x x hy hx)

/-- If a set `B` of red rows meets every support from rank `k` on, then the
row keeps only finitely many classes. -/
theorem defeat (s : ℕ → Set I) (red B : Set I) (sub : B ⊆ red) (k : ℕ)
    (meet : ∀ n ≥ k, (s n ∩ B).Nonempty) :
    {n | Disjoint (s n) red}.Finite := by
  apply (finite_Iio k).subset
  intro n hn
  by_contra ge
  obtain ⟨x, hx, hb⟩ := meet n (not_lt.mp ge)
  exact disjoint_left.mp hn hx (sub hb)

end Erdos601.RowColoring
#print axioms Erdos601.RowColoring.antichain
#print axioms Erdos601.RowColoring.retained_test
#print axioms Erdos601.RowColoring.unbounded_of_infinite
#print axioms Erdos601.RowColoring.escape
#print axioms Erdos601.RowColoring.dense_survive
#print axioms Erdos601.RowColoring.dense_red
#print axioms Erdos601.RowColoring.generic_good
#print axioms Erdos601.RowColoring.separate
#print axioms Erdos601.RowColoring.defeat
