import Erdos601NullCovering
import Erdos601Graph

namespace Erdos601.StrategicFusion

open Set Ordinal
open scoped Ordinal Cardinal

universe u
variable {V : Type u}

abbrev Transcript (V : Type u) := List (Set V × V)

def chosen (h : Transcript V) : Set V := {v | v ∈ h.map Prod.snd}

@[simp] private theorem chosen_cons (U : Set V) (v : V) (h : Transcript V) :
    chosen ((U, v) :: h) = insert v (chosen h) := by
  ext x
  simp [chosen]

def comparison (p : V → List V) (x y : V) : Prop :=
  x = y ∨ PathAncestor p x y ∨ PathAncestor p y x

private theorem comparison_symm {p : V → List V} {x y : V} :
    comparison p x y → comparison p y x := by
  rintro (eq | down | up)
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inr down)
  · exact Or.inr (Or.inl up)

def remaining (p : V → List V) (X S : Set V) : Set V :=
  {v ∈ X | ∀ x ∈ S, ¬ comparison p x v}

variable [LinearOrder V] [WellFoundedLT V]

def Legal (p : V → List V) (X : Set V) (γ : Ordinal.{u})
    (h : Transcript V) (U : Set V) : Prop :=
  inheritedType U = ω ^ γ ∧ U ⊆ remaining p X (chosen h)

def Follows (p : V → List V) (X : Set V) (γ : Ordinal.{u})
    (move : Transcript V → Set V → V) (play : ℕ → Transcript V) : Prop :=
  play 0 = [] ∧ ∀ n, ∃ U, Legal p X γ (play n) U ∧
    play (n + 1) = (U, move (play n) U) :: play n

private theorem full_of_small_deletion {γ : Ordinal.{u}} {X D : Set V}
    (full : inheritedType X = ω ^ γ) (small : inheritedType (X ∩ D) < ω ^ γ) :
    inheritedType (X \ D) = ω ^ γ := by
  have split : (X \ D) ∪ (X ∩ D) = X := by
    ext v
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    tauto
  exact (omega_power_union γ _ _ (split.symm ▸ full)).resolve_right small.ne

private theorem finite_residual (p : V → List V) (X : Set V) (γ : Ordinal.{u})
    (full : inheritedType X = ω ^ γ)
    (small : ∀ x ∈ X, inheritedType (X ∩ {v | comparison p x v}) < ω ^ γ)
    {S : Set V} (finite : S.Finite) (sub : S ⊆ X) :
    inheritedType (remaining p X S) = ω ^ γ := by
  classical
  induction S, finite using Set.Finite.induction_on with
  | empty => simpa [remaining] using full
  | @insert x S _ _ ih =>
    have previous := ih (subset_insert x S |>.trans sub)
    have subX : remaining p X S ⊆ X := fun _ hv => hv.1
    have retract : remaining p X (insert x S) = remaining p X S \ {v | comparison p x v} := by
      ext v
      constructor
      · intro hv
        exact ⟨⟨hv.1, fun y hy => hv.2 y (Or.inr hy)⟩, hv.2 x (mem_insert x S)⟩
      · rintro ⟨⟨hv, avoids⟩, avoidX⟩
        refine ⟨hv, fun y hy => ?_⟩
        rcases Set.mem_insert_iff.mp hy with eq | hy
        · exact eq ▸ avoidX
        · exact avoids y hy
    rw [retract]
    apply full_of_small_deletion previous
    exact (Ordinal.type_mono (inter_subset_inter_left _ subX)).trans_lt
      (small x (sub (mem_insert x S)))

private theorem full_of_cross_independence (p : V → List V) (X : Set V) (γ : Ordinal.{u})
    (full : inheritedType X = ω ^ γ) (uncountable : ℵ₀ < (ω ^ γ).card)
    {L R : Set V} (leftCountable : L.Countable) (rightCountable : R.Countable)
    (cross : ∀ x ∈ L, ∀ y ∈ R, ¬ comparison p x y)
    (last : ∀ v, (p v).getLast? = some v) :
    inheritedType (remaining p X L) = ω ^ γ ∨ inheritedType (remaining p X R) = ω ^ γ := by
  let A : Set V := ⋃ x ∈ L ∪ R, {v | v ∈ p x}
  have countA : A.Countable := (leftCountable.union rightCountable).biUnion
    fun x _ => (List.finite_toSet (p x)).countable
  have hsmall : inheritedType (X ∩ A) < ω ^ γ := by
    apply lt_of_le_of_ne (full ▸ Ordinal.type_mono (inter_subset_left : X ∩ A ⊆ X))
    intro eq
    have cards := congrArg Ordinal.card eq
    rw [inheritedType, Ordinal.card_type] at cards
    have cardSmall : #(X ∩ A : Set V) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr (countA.mono inter_subset_right)
    rw [cards] at cardSmall
    exact uncountable.not_ge cardSmall
  have fullTail := full_of_small_deletion full hsmall
  have covers : (remaining p X L ∩ (X \ A)) ∪ (remaining p X R ∩ (X \ A)) = X \ A := by
    refine subset_antisymm (union_subset inter_subset_right inter_subset_right) ?_
    intro z hz
    by_cases hl : z ∈ remaining p X L
    · exact Or.inl ⟨hl, hz⟩
    right
    refine ⟨⟨hz.1, ?_⟩, hz⟩
    intro y hy hyz
    have yDown : y = z ∨ PathAncestor p y z := by
      rcases hyz with eq | down | up
      · exact Or.inl eq
      · exact Or.inr down
      · exact False.elim (hz.2 (mem_iUnion₂.mpr ⟨y, Or.inr hy,
          up.1.subset (List.mem_of_getLast? (last z))⟩))
    have badL : ∃ x ∈ L, comparison p x z := by
      by_contra! clear
      exact hl ⟨hz.1, clear⟩
    obtain ⟨x, hx, hxz⟩ := badL
    apply cross x hx y hy
    rcases hxz with eq | down | up
    · subst x
      exact yDown.elim (fun eq => Or.inl eq.symm) (fun h => Or.inr (Or.inr h))
    · rcases yDown with rfl | yDown
      · exact Or.inr (Or.inl down)
      · exact PathAncestor.predecessor_comparable down yDown
    · exact False.elim (hz.2 (mem_iUnion₂.mpr ⟨x, Or.inl hx,
        up.1.subset (List.mem_of_getLast? (last z))⟩))
  have h := omega_power_union γ _ _ (covers.symm ▸ fullTail)
  apply h.imp <;> intro eq
  all_goals
    exact le_antisymm (full ▸ Ordinal.type_mono (fun _ hv => hv.1))
      (eq ▸ Ordinal.type_mono inter_subset_left)

/-- In the countable game with arbitrary full reservoir offers, any responding
strategy has a following play whose total comparison residual is still full. -/
theorem no_winning_response (p : V → List V) (last : ∀ v, (p v).getLast? = some v)
    (X : Set V) (γ : Ordinal.{u}) (full : inheritedType X = ω ^ γ)
    (uncountable : ℵ₀ < (ω ^ γ).card)
    (small : ∀ x ∈ X, inheritedType (X ∩ {v | comparison p x v}) < ω ^ γ)
    (move : Transcript V → Set V → V) (valid : ∀ h U, Legal p X γ h U → move h U ∈ U) :
    ∃ play : ℕ → Transcript V, Follows p X γ move play ∧
      inheritedType (remaining p X (⋃ n, chosen (play n))) = ω ^ γ := by
  let offer (h k : Transcript V) := remaining p X (chosen h ∪ chosen k)
  let advance (h k : Transcript V) := (offer h k, move h (offer h k)) :: h
  let run : ℕ → Transcript V × Transcript V := fun n => Nat.rec ([], [])
    (fun _ state => (advance state.1 state.2, advance state.2 (advance state.1 state.2))) n
  have step (h k : Transcript V) (hh : chosen h ⊆ X) (hk : chosen k ⊆ X) :
      Legal p X γ h (offer h k) ∧ move h (offer h k) ∈ offer h k ∧ chosen (advance h k) ⊆ X := by
    have legal : Legal p X γ h (offer h k) := by
      refine ⟨finite_residual p X γ full small ?_ (union_subset hh hk), ?_⟩
      · exact (List.finite_toSet (h.map Prod.snd)).union (List.finite_toSet (k.map Prod.snd))
      · exact fun v hv => ⟨hv.1, fun x hx => hv.2 x (Or.inl hx)⟩
    have hm := valid h _ legal
    refine ⟨legal, hm, ?_⟩
    unfold advance
    rw [chosen_cons]
    exact Set.insert_subset_iff.mpr ⟨hm.1, hh⟩
  have invariant (n : ℕ) : chosen (run n).1 ⊆ X ∧ chosen (run n).2 ⊆ X ∧
      ∀ x ∈ chosen (run n).1, ∀ y ∈ chosen (run n).2, ¬ comparison p x y := by
    induction n with
    | zero => simp [run, chosen]
    | succ n ih =>
      obtain ⟨_, hnew, hleft⟩ := step (run n).1 (run n).2 ih.1 ih.2.1
      obtain ⟨_, knew, hright⟩ := step (run n).2 (advance (run n).1 (run n).2) ih.2.1 hleft
      refine ⟨hleft, hright, ?_⟩
      intro x hx y hy
      change y ∈ chosen (advance (run n).2 (advance (run n).1 (run n).2)) at hy
      rw [show advance (run n).2 (advance (run n).1 (run n).2) = _ from rfl, chosen_cons] at hy
      rcases Set.mem_insert_iff.mp hy with eq | hold
      · subst y
        exact knew.2 x (Or.inr hx)
      · change x ∈ chosen (advance (run n).1 (run n).2) at hx
        rw [show advance (run n).1 (run n).2 = _ from rfl, chosen_cons] at hx
        rcases Set.mem_insert_iff.mp hx with eq | hx
        · subst x
          exact fun ht => hnew.2 y (Or.inr hold) (comparison_symm ht)
        · exact ih.2.2 x hx y hold
  have legalL (n : ℕ) : Legal p X γ (run n).1 (offer (run n).1 (run n).2) :=
    (step _ _ (invariant n).1 (invariant n).2.1).1
  have legalR (n : ℕ) : Legal p X γ (run n).2 (offer (run n).2 (advance (run n).1 (run n).2)) :=
    (step _ _ (invariant n).2.1 (step _ _ (invariant n).1 (invariant n).2.1).2.2).1
  have nestingL : Monotone (fun n => chosen (run n).1) := by
    apply monotone_nat_of_le_succ
    intro n
    change chosen (run n).1 ⊆ chosen (advance (run n).1 (run n).2)
    unfold advance
    rw [chosen_cons]
    exact subset_insert _ _
  have nestingR : Monotone (fun n => chosen (run n).2) := by
    apply monotone_nat_of_le_succ
    intro n
    change chosen (run n).2 ⊆ chosen (advance (run n).2 (advance (run n).1 (run n).2))
    unfold advance
    rw [chosen_cons]
    exact subset_insert _ _
  have crossAll : ∀ x ∈ ⋃ n, chosen (run n).1, ∀ y ∈ ⋃ n, chosen (run n).2,
      ¬ comparison p x y := by
    intro x hx y hy
    obtain ⟨n, hx⟩ := mem_iUnion.mp hx
    obtain ⟨m, hy⟩ := mem_iUnion.mp hy
    exact (invariant (max n m)).2.2 x (nestingL (le_max_left n m) hx)
      y (nestingR (le_max_right n m) hy)
  have result := full_of_cross_independence p X γ full uncountable
    (Set.countable_iUnion fun n => (List.finite_toSet ((run n).1.map Prod.snd)).countable)
    (Set.countable_iUnion fun n => (List.finite_toSet ((run n).2.map Prod.snd)).countable)
    crossAll last
  rcases result with hl | hr
  · exact ⟨fun n => (run n).1, ⟨rfl, fun n => ⟨_, legalL n, rfl⟩⟩, hl⟩
  · exact ⟨fun n => (run n).2, ⟨rfl, fun n => ⟨_, legalR n, rfl⟩⟩, hr⟩

end Erdos601.StrategicFusion

#print axioms Erdos601.StrategicFusion.no_winning_response
