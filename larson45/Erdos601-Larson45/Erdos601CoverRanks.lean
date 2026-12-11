import Mathlib.Data.Set.Countable
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Exponential

/-! Well-founded ranks of bounded profiles for cofinite ordinal covers. -/
namespace Erdos601.CoverRanks

open Set Ordinal Cardinal
universe u v

/-- Strict comparison at all but finitely many indices. -/
def Below {I A : Type*} [LT A] (f g : I → A) : Prop :=
  {i | ¬ f i < g i}.Finite

theorem below_wellFounded {I A : Type*} [Uncountable I] [LT A]
    [WellFoundedLT A] : WellFounded (Below (I := I) (A := A)) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have bad : (⋃ n : ℕ, {i : I | ¬ f (n + 1) i < f n i}).Countable :=
    countable_iUnion fun n ↦ (hf n).countable
  obtain ⟨i, -, hi⟩ := not_subset.mp (show ¬ (univ : Set I) ⊆ _ from
    fun h ↦ not_countable_univ (bad.mono h))
  have down (n : ℕ) : f (n + 1) i < f n i := by
    by_contra hn
    exact hi (mem_iUnion.mpr ⟨n, hn⟩)
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt : WellFounded (· < · : A → A → Prop))).false ⟨fun n ↦ f n i, down⟩

instance {I A : Type*} [Uncountable I] [LT A] [WellFoundedLT A] :
    IsWellFounded (I → A) Below := ⟨below_wellFounded⟩

theorem rank_mono {I A : Type*} [Uncountable I] [Preorder A] [WellFoundedLT A]
    {f g : I → A} (h : ∀ i, f i ≤ g i) :
    IsWellFounded.rank Below f ≤ IsWellFounded.rank Below g := by
  rw [IsWellFounded.rank_eq Below f]
  apply Ordinal.iSup_le
  intro p
  have pg : Below p.1 g := Set.Finite.subset p.2 (fun i hi hp ↦ hi (hp.trans_le (h i)))
  exact Order.succ_le_of_lt (IsWellFounded.rank_lt_of_rel pg)

/-- An order-preserving map of well-founded relations can raise ranks.
This applies to restriction when the induced exception ideal is proper. -/
theorem rank_le_of_relation_map {A B : Type u} (r : A → A → Prop) (s : B → B → Prop)
    [IsWellFounded A r] [IsWellFounded B s] (g : A → B)
    (preserves : ∀ ⦃x y⦄, r x y → s (g x) (g y)) (a : A) :
    IsWellFounded.rank r a ≤ IsWellFounded.rank s (g a) := by
  induction a using IsWellFounded.induction r with
  | ind a ih =>
    rw [IsWellFounded.rank_eq r a]
    apply Ordinal.iSup_le
    intro x
    exact Order.succ_le_of_lt ((ih x.1 x.2).trans_lt
      (IsWellFounded.rank_lt_of_rel (preserves x.2)))

/-- If predecessors of a shifted node either have rank below the constant
cut or are bounded by an earlier shifted node, the fixed cut adds at most
itself to the source rank. -/
theorem rank_fixed_shift {A B : Type u} (r : A → A → Prop) (s : B → B → Prop)
    [IsWellFounded A r] [IsWellFounded B s] (g : A → B) (ρ : Ordinal.{u})
    (predecessor : ∀ ⦃a b⦄, s b (g a) → IsWellFounded.rank s b < ρ ∨
      ∃ a', r a' a ∧ IsWellFounded.rank s b ≤ IsWellFounded.rank s (g a')) (a : A) :
    IsWellFounded.rank s (g a) ≤ ρ + IsWellFounded.rank r a := by
  induction a using IsWellFounded.induction r with
  | ind a ih =>
    rw [IsWellFounded.rank_eq s (g a)]
    apply Ordinal.iSup_le
    intro b
    apply Order.succ_le_of_lt
    rcases predecessor b.2 with low | ⟨a', ha', hb⟩
    · exact low.trans_le le_self_add
    · exact (hb.trans (ih a' ha')).trans_lt
        ((add_lt_add_iff_left ρ).2 (IsWellFounded.rank_lt_of_rel ha'))

/-- Replacing each node by an increasing sequence of length `ρ`, with all
copies of earlier nodes below the zero copy, multiplies the lower rank
bound by `ρ` on the left. -/
theorem rank_mul_lower {A B : Type u} (r : A → A → Prop) (s : B → B → Prop)
    [IsWellFounded A r] [IsWellFounded B s] (g : A → Ordinal.{u} → B) (ρ : Ordinal.{u})
    (within : ∀ a ⦃c d⦄, c < d → d < ρ → s (g a c) (g a d))
    (across : ∀ ⦃a b⦄, r b a → ∀ d < ρ, s (g b d) (g a 0)) (a : A) :
    ρ * IsWellFounded.rank r a ≤ IsWellFounded.rank s (g a 0) := by
  have withinRank (b : A) (d : Ordinal.{u}) (hd : d < ρ) :
      IsWellFounded.rank s (g b 0) + d ≤ IsWellFounded.rank s (g b d) := by
    induction d using Ordinal.lt_wf.induction with
    | h d ih =>
      by_cases hz : d = 0
      · simp [hz]
      apply le_of_not_gt
      intro fails
      obtain ⟨c, hc, hbound⟩ := (Ordinal.lt_add_iff hz).mp fails
      exact (not_lt_of_ge (hbound.trans (ih c hc (hc.trans hd))))
        (IsWellFounded.rank_lt_of_rel (within b hc hd))
  induction a using IsWellFounded.induction r with
  | ind a ih =>
    rw [IsWellFounded.rank_eq r a, Ordinal.mul_iSup]
    apply Ordinal.iSup_le
    intro b
    rw [Order.succ_eq_add_one]
    apply le_of_not_gt
    intro fails
    obtain ⟨d, hd, hbound⟩ := Ordinal.lt_mul_add_one_iff.mp fails
    have below := add_le_add_left (ih b.val b.property) d
    exact (not_lt_of_ge ((hbound.trans below).trans (withinRank b.val d hd)))
      (IsWellFounded.rank_lt_of_rel (across b.property d hd))

/-- For profile realizations, the ordinal lower bound on rank follows from a
strictly smaller profile at successor exponents and weak bounds at restrictions. -/
theorem exponent_le_rank {I : Type u} [Uncountable I] {b : Ordinal.{u}}
    (realizes : Ordinal.{u} → (I → b.ToType) → Prop)
    (restrict : ∀ {a c f}, a < c → realizes c f → ∃ g, realizes a g ∧ ∀ i, g i ≤ f i)
    (successor : ∀ {a f}, realizes (Order.succ a) f → ∃ g, realizes a g ∧ Below g f)
    {a : Ordinal.{u}} {f : I → b.ToType} (h : realizes a f) :
    a ≤ IsWellFounded.rank Below f := by
  revert f
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    intro f h
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit a with hzero | ⟨c, rfl⟩ | hlim
    · have ha : a = 0 := le_antisymm (hzero (zero_le : (0 : Ordinal) ≤ a)) zero_le
      subst a
      exact zero_le
    · obtain ⟨g, hg, hgf⟩ := successor h
      exact Order.succ_le_of_lt ((ih _ (Order.lt_succ c) hg).trans_lt
        (IsWellFounded.rank_lt_of_rel hgf))
    · by_contra hn
      have hnext := hlim.succ_lt (lt_of_not_ge hn)
      obtain ⟨g, hg, hgf⟩ := restrict hnext h
      exact (not_le_of_gt (Order.lt_succ _)) ((ih _ hnext hg).trans (rank_mono hgf))

/-- The reverse rank implication on an ordinal interval where the same
profile can be used at limits and a strict predecessor can be repeated. -/
theorem realizes_of_le_rank {I : Type u} [Uncountable I] {b γ : Ordinal.{u}}
    (realizes : Ordinal.{u} → (I → b.ToType) → Prop)
    (base : ∀ f, realizes 0 f)
    (extend : ∀ {a f g}, Order.succ a < γ → Below g f → realizes a g →
      realizes (Order.succ a) f)
    (limit : ∀ {a f}, a < γ → Order.IsSuccLimit a → (∀ c < a, realizes c f) → realizes a f)
    {a : Ordinal.{u}} {f : I → b.ToType} (ha : a < γ)
    (hr : a ≤ IsWellFounded.rank Below f) : realizes a f := by
  revert f
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    intro f hr
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit a with hzero | ⟨c, rfl⟩ | hlim
    · have hz : a = 0 := le_antisymm (hzero (zero_le : (0 : Ordinal) ≤ a)) zero_le
      subst a
      exact base f
    · have hl := (Order.lt_succ c).trans_le hr
      rw [IsWellFounded.rank_eq Below f, Ordinal.lt_iSup_iff] at hl
      obtain ⟨⟨g, hgf⟩, hg⟩ := hl
      exact extend ha hgf (ih c (Order.lt_succ c) ((Order.lt_succ c).trans ha)
        (Order.lt_succ_iff.mp hg))
    · exact limit ha hlim (fun c hc ↦ ih c hc (hc.trans ha) (hc.le.trans hr))

theorem rank_card_le {I A : Type u} [Uncountable I] [LT A] [WellFoundedLT A]
    (f : I → A) : (IsWellFounded.rank Below f).card ≤ #(I → A) := by
  classical
  let r := IsWellFounded.rank Below f
  change r.card ≤ #(I → A)
  rw [← Cardinal.mk_toType]
  have h (a : r.ToType) : ∃ g : I → A, IsWellFounded.rank Below g = (a : Ordinal) :=
    IsWellFounded.mem_range_rank_of_le a.toOrd.2.le
  choose g hg using h
  apply Cardinal.mk_le_of_injective (f := g)
  intro a b hab
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext ((hg a).symm.trans ((congrArg
    (IsWellFounded.rank Below) hab).trans (hg b))))

/-- On a common late block, a nonempty restriction has a smaller leading
exponent. All exceptions are among the labels omitting any one of its points. -/
theorem later_profile {I J V : Type u} [Preorder J] [LinearOrder V] [WellFoundedLT V]
    (b : Ordinal.{u}) (positiveBase : 0 < b) (S : I → Set V) (block : J → Set V)
    (cofinite : ∀ x : V, {i | x ∉ S i}.Finite)
    (nonemptyBlock : ∀ j, (block j).Nonempty)
    (commonBound : ∀ f : I → J, ∃ j, ∀ i, f i < j)
    (bounded : ∀ i, ∃ k, ∀ j > k,
      typeLT ↥(S i ∩ block j) < b ^ log b (typeLT ↥(S i))) :
    ∃ j, Below (fun i ↦ log b (typeLT ↥(S i ∩ block j)))
      (fun i ↦ log b (typeLT ↥(S i))) := by
  classical
  choose k hk using bounded
  obtain ⟨j, hj⟩ := commonBound k
  obtain ⟨x, hx⟩ := nonemptyBlock j
  refine ⟨j, (cofinite x).subset ?_⟩
  intro i bad hxi
  have nz : typeLT ↥(S i ∩ block j) ≠ 0 := fun hz ↦
    (Ordinal.type_eq_zero_iff_isEmpty.mp hz).false ⟨x, hxi, hx⟩
  have le : log b (typeLT ↥(S i)) ≤ log b (typeLT ↥(S i ∩ block j)) := le_of_not_gt bad
  exact (not_le_of_gt (hk i j (hj i)))
    ((Ordinal.opow_le_opow_right positiveBase le).trans (Ordinal.opow_log_le_self b nz))

/-- Above-every-bound success is unchanged when deleting a locally finite
set of rows, provided finite row deletions preserve each bounded witness. -/
theorem avoid_locally_finite {V R : Type*} [Preorder R]
    (row : V → R) (covers : Set V → Prop) (allowed : Set R) (cut : R) (ladder : Set R)
    (locallyFinite : ∀ b < cut, (ladder ∩ Iio b).Finite)
    (trim : ∀ (B : Set V) (E : Set R), E.Finite → covers B →
      covers {v ∈ B | row v ∉ E})
    (success : ∀ γ < cut, ∃ b < cut, ∃ B : Set V, covers B ∧
      ∀ v ∈ B, row v ∈ allowed ∧ γ ≤ row v ∧ row v < b) :
    ∀ γ < cut, ∃ b < cut, ∃ B : Set V, covers B ∧
      ∀ v ∈ B, row v ∈ allowed \ ladder ∧ γ ≤ row v ∧ row v < b := by
  intro γ hγ
  obtain ⟨b, hb, B, hc, hr⟩ := success γ hγ
  refine ⟨b, hb, {v ∈ B | row v ∉ ladder ∩ Iio b}, trim _ _ (locallyFinite b hb) hc, ?_⟩
  intro v hv
  obtain ⟨ha, hl, hu⟩ := hr v hv.1
  exact ⟨⟨ha, fun hx ↦ hv.2 ⟨hx,hu⟩⟩,hl,hu⟩

end Erdos601.CoverRanks

#print axioms Erdos601.CoverRanks.below_wellFounded
#print axioms Erdos601.CoverRanks.rank_mono
#print axioms Erdos601.CoverRanks.rank_le_of_relation_map
#print axioms Erdos601.CoverRanks.rank_fixed_shift
#print axioms Erdos601.CoverRanks.rank_mul_lower
#print axioms Erdos601.CoverRanks.exponent_le_rank
#print axioms Erdos601.CoverRanks.realizes_of_le_rank
#print axioms Erdos601.CoverRanks.rank_card_le
#print axioms Erdos601.CoverRanks.later_profile
#print axioms Erdos601.CoverRanks.avoid_locally_finite
