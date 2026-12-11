import Erdos601CohenRows
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-! Thinning exact classes in each later row, leaving at most one
contact with any earlier row. No stationarity hypothesis. -/
namespace Erdos601.RowContacts
open Set
variable {I V : Type*}

/-- An infinite sequence of finite supports with finite fibers has
a strictly increasing subsequence of pairwise disjoint supports. -/
theorem thin (s : ℕ → Set I) (fin : ∀ n, (s n).Finite)
    (fib : ∀ i, {n | i ∈ s n}.Finite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ a b, a ≠ b → Disjoint (s (f a)) (s (f b)) := by
  classical
  have next (n : ℕ) (h : ∀ j : ℕ, j < n → ℕ) :
      ∃ k, ∀ j (lt : j < n), h j lt < k ∧ Disjoint (s (h j lt)) (s k) := by
    let u (j : Iio n) := h j.val j.property
    let bad (j : Iio n) := Iic (u j) ∪ ⋃ i ∈ s (u j), {k | i ∈ s k}
    have small (j : Iio n) : (bad j).Finite :=
      (finite_Iic _).union ((fin _).biUnion (fun i _ ↦ fib i))
    obtain ⟨k,hk⟩ := (Set.finite_iUnion small).exists_notMem
    refine ⟨k,fun j lt ↦ ?_⟩
    have good : k ∉ bad ⟨j,lt⟩ := fun he ↦ hk (mem_iUnion.mpr ⟨_,he⟩)
    exact ⟨lt_of_not_ge (fun he ↦ good (Or.inl he)),
      disjoint_left.mpr fun i hi hi' ↦ good (Or.inr (mem_iUnion₂.mpr ⟨i,hi,hi'⟩))⟩
  let step := fun n h ↦ (next n h).choose
  let f := wellFounded_lt.fix (C := fun _ : ℕ ↦ ℕ) step
  have spec (n : ℕ) : ∀ j < n, f j < f n ∧ Disjoint (s (f j)) (s (f n)) := by
    have he : f n = step n (fun j _ ↦ f j) := WellFounded.fix_eq _ _ _
    exact he.symm ▸ (next n (fun j _ ↦ f j)).choose_spec
  refine ⟨f,fun a b h ↦ (spec b a h).1,?_⟩
  intro a b ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact (spec b a lt).2
  · exact (spec a b gt).2.symm

/-- The finite-contact result implies point-finiteness because a
vertex can occur on paths in at most one component of the later row. -/
theorem one_contact (F : ℕ → Finset V) (row : V → I)
    (separate : ∀ n m, n ≠ m → Disjoint (F n : Set V) (F m : Set V))
    (single : ∀ n, ∀ x ∈ F n, ∀ y ∈ F n, row x = row y → x = y)
    (contacts : ∀ i, {x | row x = i ∧ ∃ n, x ∈ F n}.Finite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ i, {x | row x = i ∧ ∃ n, x ∈ F (f n)}.Subsingleton := by
  classical
  let s := fun n ↦ row '' (F n : Set V)
  have fib (i : I) : {n | i ∈ s n}.Finite := by
    have tiny (x : V) : {n | x ∈ F n}.Subsingleton := by
      intro n hn m hm
      by_contra ne
      exact disjoint_left.mp (separate n m ne) hn hm
    apply ((contacts i).biUnion (fun x _ ↦ (tiny x).finite)).subset
    rintro n ⟨x,hx,eq⟩
    exact mem_iUnion₂.mpr ⟨x,⟨eq,n,hx⟩,hx⟩
  obtain ⟨f,mono,dis⟩ := thin s (fun n ↦ (F n).finite_toSet.image row) fib
  refine ⟨f,mono,?_⟩
  rintro i x ⟨hx,n,hn⟩ y ⟨hy,m,hm⟩
  by_cases h : n = m
  · subst m
    exact single _ _ hn _ hm (hx.trans hy.symm)
  · exact (disjoint_left.mp (dis n m h) (show i ∈ s (f n) from ⟨x,hn,hx⟩)
      ⟨y,hm,hy⟩).elim

/-- A finite earlier history of rows excludes only finitely many
indices of the thinned list. -/
theorem escape (s : ℕ → Set I)
    (apart : ∀ a b, a ≠ b → Disjoint (s a) (s b))
    (B : Set I) (small : B.Finite) (m : ℕ) :
    ∃ n > m, Disjoint (s n) B := by
  have tiny (i : I) : {n | i ∈ s n}.Subsingleton := by
    intro a ha b hb
    by_contra ne
    exact disjoint_left.mp (apart a b ne) ha hb
  obtain ⟨n,hn⟩ := ((finite_Iic m).union
    (small.biUnion (fun i _ ↦ (tiny i).finite))).exists_notMem
  exact ⟨n,lt_of_not_ge (fun h ↦ hn (Or.inl h)),
    disjoint_left.mpr (fun i hi hb ↦ hn (Or.inr (mem_iUnion₂.mpr ⟨i,hb,hi⟩)))⟩

end Erdos601.RowContacts
#print axioms Erdos601.RowContacts.thin
#print axioms Erdos601.RowContacts.one_contact
#print axioms Erdos601.RowContacts.escape
