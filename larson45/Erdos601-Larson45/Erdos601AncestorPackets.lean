import Erdos601DescendantRank

/-! Reflection from small residuals to fixed finite ancestor traces. -/
namespace Erdos601.AncestorPackets

open Set Order Ordinal Erdos601.Adaptive Erdos601.CohenRows Erdos601.DescendantRank
open Erdos601.DescendantRank.Array (countable_iff_bdd)
open scoped Cardinal Ordinal

theorem closure_club (f : Index → Index) : IsClub {d | ∀ i < d, f i < d} := by
  classical
  constructor
  · intro A hA _ _ d lub i hi
    have exists_above : ∃ x ∈ A, i < x := by
      by_contra h
      push Not at h
      exact hi.not_ge (lub.2 h)
    obtain ⟨x, hx, hix⟩ := exists_above
    exact (hA hx i hix).trans_le (lub.1 hx)
  · intro a
    have past_count (b : Index) : (Iic b).Countable :=
      ((past_countable b).insert b).mono (fun _ h ↦ h.eq_or_lt.imp_right id)
    have above (b : Index) : ∃ c, b < c := by
      by_contra h
      push Not at h
      exact index_uncountable ((past_count b).mono fun x _ ↦ h x)
    have step_exists (b : Index) : ∃ c, b < c ∧ ∀ i ≤ b, f i < c := by
      obtain ⟨bound, bounded⟩ := (countable_iff_bdd _).mp ((past_count b).image f)
      obtain ⟨c, hc⟩ := above (max b bound)
      exact ⟨c, (le_max_left _ _).trans_lt hc, fun i hi ↦
        (bounded ⟨i, hi, rfl⟩).trans_lt ((le_max_right _ _).trans_lt hc)⟩
    choose step step_gt using step_exists
    let g : ℕ → Index := Nat.rec a (fun _ b ↦ step b)
    have bdd : BddAbove (range g) := (countable_iff_bdd _).mp (countable_range g)
    obtain ⟨d, hd, least⟩ := wellFounded_lt.has_min (upperBounds (range g)) bdd
    have g_le (n : ℕ) : g n ≤ d := hd (mem_range_self n)
    refine ⟨d, ?_, g_le 0⟩
    intro i hi
    have hit : ∃ n, i ≤ g n := by
      by_contra h
      push Not at h
      exact least i (by rintro _ ⟨n, rfl⟩; exact (h n).le) hi
    obtain ⟨n, hn⟩ := hit
    exact ((step_gt (g n)).2 i hn).trans_le (g_le (n + 1))

variable {V : Type}

noncomputable def trace (p : V → List V) (W : Set V) (x : V) : Finset W := by
  classical
  exact (p x).toFinset.preimage Subtype.val Subtype.val_injective.injOn

@[simp]
theorem mem_trace {p : V → List V} {W : Set V} {a : W} {x : V} :
    a ∈ trace p W x ↔ a.val ∈ p x := by
  classical
  simp [trace]

def fiber (p : V → List V) (W : Set V) (F : Finset W) : Set V :=
  {x | trace p W x = F}

variable [LinearOrder V] [WellFoundedLT V]

theorem exists_fiber_rank (R : DescendantRank.Array V) (p : V → List V) {W : Set V}
    (count : W.Countable) {d : Index} {m : ℕ} (pass : R.rank univ d m) :
    ∃ F : Finset W, R.rank (fiber p W F) d m := by
  let _ : Countable W := count.to_subtype
  have eq : R.part univ d = ⋃ F : Finset W, R.part (fiber p W F) d := by
    ext x
    simp only [DescendantRank.Array.part, mem_ofPred_eq, mem_univ, mem_iUnion, fiber, true_iff]
    exact ⟨trace p W x.val, rfl⟩
  change Hit _ _ (R.part univ d) at pass
  rw [eq] at pass
  exact hit_cover _ _ _ pass

private theorem power_lower (I : Type*) [LinearOrder I] {Z : Type*} [LinearOrder Z]
    {A : Set Z} {n : ℕ} (h : Power I (n + 1) A) : Power I n A := by
  obtain ⟨U, many, B, req, _⟩ := h
  have ne : U.Nonempty := by
    by_contra h
    exact many (by rw [not_nonempty_iff_eq_empty.mp h]; exact countable_empty)
  obtain ⟨i, hi⟩ := ne
  exact power_mono (req i hi).1 (req i hi).2

private theorem rank_antitone (R : DescendantRank.Array V) (A : Set V) (d : Index) :
    Antitone (fun m ↦ R.rank A d m) := by
  apply antitone_nat_of_succ_le
  intro m h good
  exact h (good.mono (fun _ hx ↦ power_lower Index hx))

/-- A row-rank preserving restriction and its small residuals make all
sufficiently high fixed traces meet each earlier witness, on a club of rows.
The witnesses can vary with the restriction. The traces stay fixed. -/
theorem club_eventual_hit (R : DescendantRank.Array V) (p : V → List V) (code tag : V → Index)
    (W : Index → Set V) (by_code : ∀ d, W d = {x | code x < d})
    (F : (d : Index) → ℕ → Finset (W d)) (X : Set V) (B : Index → Set V)
    (preserves : ∀ d m, R.rank (fiber p (W d) (F d m) ∩ X) d m)
    (count : ∀ i, (B i).Countable) (tags : ∀ i a, a ∈ B i → a ∈ X ∧ i < tag a)
    (small : ∀ i, inheritedType (X \ {x | ∃ a ∈ B i, a ∈ p x}) < threshold) :
    ∃ C : Set Index, IsClub C ∧
      ∀ d ∈ C, ∀ i < d, ∃ N : ℕ, ∀ m ≥ N,
        ∃ a : W d, a ∈ F d m ∧ a.val ∈ B i ∧ a.val ∈ X ∧ i < tag a.val := by
  classical
  let residual (i : Index) := X \ {x | ∃ a ∈ B i, a ∈ p x}
  have rowBound (i : Index) : BddAbove (R.fullRows (residual i)) :=
    (countable_iff_bdd _).mp (R.countable_fullRows_of_small _ (small i))
  have codeBound (i : Index) : BddAbove (code '' B i) :=
    (countable_iff_bdd _).mp ((count i).image code)
  let f (i : Index) := max (rowBound i).choose (codeBound i).choose
  refine ⟨_, closure_club f, ?_⟩
  intro d hd i hi
  have lt : f i < d := hd i hi
  have notFull : d ∉ R.fullRows (residual i) := fun h ↦
    ((le_max_left _ _).trans_lt lt).not_ge ((rowBound i).choose_spec h)
  obtain ⟨N, fail⟩ := not_forall.mp (fun h ↦ notFull ((R.full_iff _ _).mpr h))
  refine ⟨N, fun m hm ↦ ?_⟩
  by_contra h
  apply fail
  apply rank_antitone R (residual i) d hm
  apply R.rank_mono (B := residual i) ?_ (preserves d m)
  rintro x ⟨heq, hx⟩
  refine ⟨hx, ?_⟩
  rintro ⟨a, ha, hpath⟩
  have haW : a ∈ W d := by
    rw [by_code]
    exact (((codeBound i).choose_spec ⟨a, ha, rfl⟩).trans (le_max_right _ _)).trans_lt lt
  let b : W d := ⟨a, haW⟩
  have hf : b ∈ F d m := by
    have et : trace p (W d) x = F d m := heq
    rw [← et]
    exact mem_trace.mpr hpath
  exact h ⟨b, hf, ha, (tags i a ha).1, (tags i a ha).2⟩

end Erdos601.AncestorPackets

#print axioms Erdos601.AncestorPackets.closure_club
#print axioms Erdos601.AncestorPackets.exists_fiber_rank
#print axioms Erdos601.AncestorPackets.club_eventual_hit
