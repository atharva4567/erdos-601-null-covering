import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.Data.Set.Finite.Lattice

/-! A one-time list guess can be moved to a stationary list guess.
The alphabet here encodes a countable ordinal and a subset of it.
The binary-to-block conversion and the final diamond diagonal are separate. -/
namespace Erdos601.Guessing
open Set
variable {I : Type*} [LinearOrder I] [WellFoundedLT I]

private theorem lub (S : Set I) (b : I) (hb : ∀ i ∈ S, i ≤ b) :
    ∃ d, IsLUB S d := by
  have ne : (upperBounds S).Nonempty := ⟨b, fun i hi ↦ hb i hi⟩
  exact ⟨_, wellFounded_lt.min_mem _ ne, fun _ h ↦ le_of_not_gt
    (wellFounded_lt.not_lt_min _ h)⟩

/-- Lists L a of functions are used only below a. A single correct
nonempty prefix for each input suffices. -/
theorem stationary_lists [Nonempty I]
    (past : ∀ a : I, (Iio a).Countable)
    (bound : ∀ S : Set I, S.Countable → ∃ b, ∀ i ∈ S, i < b)
    (L : I → Set (I → I × Set I)) (small : ∀ a, (L a).Countable)
    (guess : ∀ f : I → I × Set I, ∃ a, (Iio a).Nonempty ∧
      ∃ g ∈ L a, ∀ i < a, g i = f i) :
    ∃ T : I → Set (Set I), (∀ d, (T d).Countable) ∧
      ∀ X : Set I, IsStationary {d | X ∩ Iio d ∈ T d} := by
  classical
  let read := fun (a : I) (g : I → I × Set I) ↦ ⋃ i ∈ Iio a, (g i).2
  let T := fun d : I ↦ ⋃ a ∈ Iic d, read a '' L a
  refine ⟨T, fun d ↦ ?_, ?_⟩
  · have h : (Iic d).Countable := ((past d).insert d).mono
      (fun _ h ↦ (le_iff_eq_or_lt.mp h).imp_right (fun l ↦ l))
    exact h.biUnion fun a _ ↦ (small a).image _
  intro X C hc
  have step (i : I) : ∃ c ∈ C, i < c := by
    obtain ⟨b,hb⟩ := bound {i} (countable_singleton i)
    obtain ⟨c,hc',le⟩ := hc.isCofinal b
    exact ⟨c,hc',(hb i rfl).trans_le le⟩
  choose c mem lt using step
  obtain ⟨a,ne,g,hg,eq⟩ := guess (fun i ↦ (c i, X ∩ Iio (c i)))
  obtain ⟨b,hb⟩ := bound _ ((past a).image c)
  obtain ⟨d,hd⟩ := lub (c '' Iio a) b (fun i hi ↦ (hb i hi).le)
  have ad : a ≤ d := by
    by_contra! da
    exact (lt d).not_ge (hd.1 ⟨d,da,rfl⟩)
  refine ⟨d,?_,hc.isLUB_mem (image_subset_iff.mpr (fun i _ ↦ mem i)) (ne.image c) hd⟩
  change X ∩ Iio d ∈ T d
  refine mem_iUnion₂.mpr ⟨a,ad,g,hg,?_⟩
  ext x
  simp only [read, mem_iUnion, mem_Iio, exists_prop, mem_inter_iff]
  constructor
  · rintro ⟨i,hi,hm⟩
    rw [eq i hi] at hm
    exact ⟨hm.1,lt_of_lt_of_le hm.2 (hd.1 ⟨i,hi,rfl⟩)⟩
  · rintro ⟨hx,xd⟩
    obtain ⟨i,hi,xi⟩ : ∃ i < a, x < c i := by
      by_contra! h
      apply xd.not_ge
      apply hd.2
      rintro _ ⟨i,hi,rfl⟩
      exact h i hi
    exact ⟨i,hi,by rw [eq i hi]; exact ⟨hx,xi⟩⟩

/-- Every unbounded target admits a bounded subset hitting all but
finitely many supports in EACH sufficiently late target row. -/
theorem greedy_cover (s : I → ℕ → Set I) (early : ∀ i n, s i n ⊆ Iio i)
    (bad : ∀ R : Set I, (∀ b, ∃ i ∈ R, b < i) →
      (∀ i ∈ R, ∀ m : ℕ, ∃ n ≥ m, Disjoint (s i n) R) → False)
    (E : Set I) :
    ∃ b : I, ∀ j ∈ E, b < j → ∃ m : ℕ, ∀ n ≥ m,
      ∃ i ∈ s j n, i ∈ E ∩ Iic b := by
  classical
  let step (j : I) (h : ∀ i : I, i < j → Prop) : Prop :=
    j ∈ E ∧ ∀ m : ℕ, ∃ n ≥ m, ∀ i ∈ s j n, ∀ lt : i < j, ¬ h i lt
  let f := wellFounded_lt.fix (C := fun _ : I ↦ Prop) step
  have spec (j : I) : f j ↔ j ∈ E ∧ ∀ m : ℕ, ∃ n ≥ m, ∀ i ∈ s j n, ¬ f i := by
    have eq : f j = step j (fun i _ ↦ f i) := WellFounded.fix_eq _ _ _
    conv => lhs; rw [eq]
    simp only [step]
    exact and_congr_right fun _ ↦ forall_congr' fun m ↦ exists_congr fun n ↦
      and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦
        ⟨fun H ↦ H (early j n hi),fun H _ ↦ H⟩
  have bounded : ¬ ∀ b, ∃ i ∈ {i | f i}, b < i := by
    intro unb
    apply bad _ unb
    intro i hi m
    obtain ⟨n,ge,h⟩ := ((spec i).mp hi).2 m
    exact ⟨n,ge,disjoint_left.mpr (fun x hx ↦ h x hx)⟩
  push Not at bounded
  obtain ⟨b,hb⟩ := bounded
  refine ⟨b,fun j hj bj ↦ ?_⟩
  have h : ¬ ∀ m : ℕ, ∃ n ≥ m, ∀ i ∈ s j n, ¬ f i :=
    fun ok ↦ bj.not_ge (hb j ((spec j).mpr ⟨hj,ok⟩))
  push Not at h
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun n hn ↦ ?_⟩
  obtain ⟨i,hi,fi⟩ := hm n hn
  exact ⟨i,hi,((spec i).mp fi).1,hb i fi⟩

/-- A single finite path can contain every word of a level, one
matching each real. The copies in a level are indexed by t ≤ n. -/
abbrev Node := Σ n : ℕ, Fin (n+1) × (Fin n → Bool)

def trace (x : ℕ → Bool) : Set Node :=
  {v | ∀ i : Fin v.1, v.2.2 i = x i.val}

theorem hit_window (x : ℕ → Bool) (t n : ℕ) (h : t ≤ n) :
    ∃ v ∈ trace x, v.1 = n ∧ v.2.1.val = t := by
  exact ⟨⟨n,⟨t,Nat.lt_succ_of_le h⟩,fun i ↦ x i.val⟩,fun _ ↦ rfl,rfl,rfl⟩

theorem trace_ad {x y : ℕ → Bool} (ne : x ≠ y) :
    (trace x ∩ trace y).Finite := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp ne
  let f : (Σ n : Fin (i+1), Fin (n.val+1) × (Fin n.val → Bool)) → Node :=
    fun v ↦ ⟨v.1.val,v.2⟩
  apply (finite_range f).subset
  rintro ⟨n,t,w⟩ ⟨hx,hy⟩
  have h : n ≤ i := by
    by_contra! lt
    exact hi ((hx ⟨i,lt⟩).symm.trans (hy ⟨i,lt⟩))
  exact ⟨⟨⟨n,Nat.lt_succ_of_le h⟩,t,w⟩,rfl⟩

/-- An infinite predetermined ladder can be almost contained in
at most one of the traces, even though all pass every window test. -/
theorem unique_almost (A : Set Node) (inf : A.Infinite) :
    {x | (A \ trace x).Finite}.Subsingleton := by
  intro x hx y hy
  by_contra ne
  apply inf
  apply (((show (A \ trace x).Finite from hx).union
    (show (A \ trace y).Finite from hy)).union (trace_ad ne)).subset
  intro v hv
  by_cases h : v ∈ trace x
  · by_cases k : v ∈ trace y
    · exact Or.inr ⟨h,k⟩
    · exact Or.inl (Or.inr ⟨hv,k⟩)
  · exact Or.inl (Or.inl ⟨hv,h⟩)

end Erdos601.Guessing
#print axioms Erdos601.Guessing.stationary_lists
#print axioms Erdos601.Guessing.greedy_cover
#print axioms Erdos601.Guessing.hit_window
#print axioms Erdos601.Guessing.trace_ad
#print axioms Erdos601.Guessing.unique_almost
