import Erdos601Graph
import Erdos601NullCovering
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

namespace Erdos601

open Set
open scoped Ordinal Cardinal

universe u

section FixedDepth

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

private def fullSlice (S : Set V) {M : ℕ} (i : Fin M) : Set V :=
  Subtype.val '' omegaSlice S M i

private theorem fullSlice_subset (S : Set V) {M : ℕ} (i : Fin M) :
    fullSlice S i ⊆ S := by
  rintro _ ⟨v, _, rfl⟩
  exact v.property

private theorem fullSlice_type (S : Set V) {M : ℕ} (i : Fin M)
    (γ : Ordinal.{u}) (hγ : 0 < γ) (hS : inheritedType S = ω ^ γ) :
    inheritedType (fullSlice S i) = ω ^ γ := by
  classical
  let e : ↥(omegaSlice S M i) ≃o ↥(fullSlice S i) :=
    { Equiv.Set.imageOfInjOn Subtype.val _ Subtype.val_injective.injOn with
      map_rel_iff' := Iff.rfl }
  have hlim : Order.IsSuccLimit (typeLT ↥S) := by
    change Order.IsSuccLimit (inheritedType S)
    rw [hS]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hγ.ne'
  exact e.ordinalType_congr.symm.trans ((omegaSlice_full_type M i hlim).trans hS)

private theorem fullSlice_disjoint (S : Set V) {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    Disjoint (fullSlice S i) (fullSlice S j) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  have heq : b = a := Subtype.ext hba
  exact Set.disjoint_left.mp (disjoint_omegaSlices (V := S) hij) ha (heq ▸ hb)

/-- Gluing once each input set has been thinned to a single forest depth. -/
private theorem glue_fixed_depth (anc : V → V → Prop) (depth : V → ℕ)
    (hdepth : ∀ {v w}, anc v w → depth v < depth w)
    (huniq : ∀ {v w z}, depth v = depth w → anc v z → anc w z → v = w)
    (m : ℕ) (rank : Fin m → ℕ) (γ : Fin m → Ordinal.{u}) (hγ : ∀ i, 0 < γ i)
    (F : Finset (Fin m)) (S : Fin m → Set V)
    (hS : ∀ i ∈ F, inheritedType (S i) = ω ^ γ i)
    (hrank : ∀ i ∈ F, ∀ v ∈ S i, depth v = rank i) :
    ∃ A ⊆ ⋃ i ∈ F, S i,
      (∀ v ∈ A, ∀ w ∈ A, ¬ anc v w) ∧
      ∀ i ∈ F, inheritedType (A ∩ S i) = ω ^ γ i := by
  classical
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_cases hf : F.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image F rank hf
      let D (k : Fin (m+1)) : Set V := fullSlice (S i) k
      let T (k : Fin (m+1)) (j : Fin m) : Set V :=
        S j \ {v | ∃ u ∈ D k, anc u v}
      have hTsub (k : Fin (m+1)) (j : Fin m) : T k j ⊆ S j := sdiff_subset
      have hone (j : Fin m) (hj : j ∈ F) {k l : Fin (m+1)}
          (hk : inheritedType (T k j) ≠ ω ^ γ j)
          (hl : inheritedType (T l j) ≠ ω ^ γ j) : k = l := by
        by_contra hkl
        have hcover : T k j ∪ T l j = S j := by
          apply Subset.antisymm (union_subset (hTsub k j) (hTsub l j))
          intro v hv
          by_cases hdel : ∃ u ∈ D k, anc u v
          · right
            refine ⟨hv, ?_⟩
            rintro ⟨w, hw, hwv⟩
            obtain ⟨u, hu, huv⟩ := hdel
            have hueq := huniq ((hrank i hi u (fullSlice_subset _ k hu)).trans
              (hrank i hi w (fullSlice_subset _ l hw)).symm) huv hwv
            exact Set.disjoint_left.mp (fullSlice_disjoint (S i) hkl) hu (hueq.symm ▸ hw)
          · exact Or.inl ⟨hv, hdel⟩
        exact (omega_power_union _ _ _ (hcover ▸ hS j hj)).elim hk hl
      let bad (j : Fin m) : Fin (m+1) :=
        if h : ∃ k, inheritedType (T k j) ≠ ω ^ γ j then h.choose else 0
      have hgood : ∃ k : Fin (m+1), ∀ j ∈ F.erase i, inheritedType (T k j) = ω ^ γ j := by
        have hns : ¬ Function.Surjective bad := by
          intro hs
          have hc := Fintype.card_le_of_surjective bad hs
          simp only [Fintype.card_fin] at hc
          omega
        have hex : ∃ k : Fin (m+1), ∀ j, bad j ≠ k := by
          by_contra! hab
          exact hns hab
        obtain ⟨k, hk⟩ := hex
        refine ⟨k, fun j hj ↦ ?_⟩
        by_contra hn
        have hex : ∃ k, inheritedType (T k j) ≠ ω ^ γ j := ⟨k, hn⟩
        apply hk j
        change (if h : ∃ l, inheritedType (T l j) ≠ ω ^ γ j then h.choose else 0) = k
        rw [dif_pos hex]
        exact hone j (Finset.mem_of_mem_erase hj) hex.choose_spec hn
      obtain ⟨k, hk⟩ := hgood
      obtain ⟨A, hA, hAanti, hAfull⟩ := ih (F.erase i) (Finset.erase_ssubset hi) (T k) hk
        (fun j hj v hv ↦ hrank j (Finset.mem_of_mem_erase hj) v (hTsub k j hv))
      have hs : inheritedType (D k) = ω ^ γ i := fullSlice_type _ _ _ (hγ i) (hS i hi)
      refine ⟨D k ∪ A, ?_, ?_, ?_⟩
      · apply union_subset
        · exact fun _ hv ↦ mem_iUnion₂.mpr ⟨i, hi, fullSlice_subset _ k hv⟩
        · apply hA.trans
          intro v hv
          obtain ⟨j, hj, hvj⟩ := mem_iUnion₂.mp hv
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_of_mem_erase hj, hTsub _ _ hvj⟩
      · intro v hv w hw h
        rcases hv with hv | hv <;> rcases hw with hw | hw
        · have hlt := hdepth h
          rw [hrank i hi v (fullSlice_subset _ k hv), hrank i hi w (fullSlice_subset _ k hw)] at hlt
          exact (lt_irrefl _ hlt)
        · obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.mp (hA hw)
          exact hwj.2 ⟨v, hv, h⟩
        · obtain ⟨j, hj, hvj⟩ := mem_iUnion₂.mp (hA hv)
          have hdv := hrank j (Finset.mem_of_mem_erase hj) v hvj.1
          have hdw := hrank i hi w (fullSlice_subset _ k hw)
          have hl : rank j < rank i := hdv ▸ hdw ▸ hdepth h
          exact (hmin j (Finset.mem_of_mem_erase hj)).not_gt hl
        · exact hAanti v hv w hw h
      · intro j hj
        apply le_antisymm ((Ordinal.type_mono inter_subset_right).trans (hS j hj).le)
        by_cases heq : j = i
        · subst j
          rw [← hs]
          exact Ordinal.type_mono (fun _ hv ↦ ⟨Or.inl hv, fullSlice_subset _ k hv⟩)
        · have hj' := Finset.mem_erase.mpr ⟨heq, hj⟩
          rw [← hAfull j hj']
          exact Ordinal.type_mono (fun _ hv ↦ ⟨Or.inr hv.1, hTsub k j hv.2⟩)
    · have hF : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
      subst F
      exact ⟨∅, empty_subset _, by simp, by simp⟩

end FixedDepth

section ForestGluing

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Finitely many antichains of prescribed positive powers of ω can be
thinned so that their union is an antichain with the same local types. -/
theorem glue_finite_power_antichains (p : V → List V) (hp : Function.Injective p)
    (m : ℕ) (γ : Fin m → Ordinal.{u}) (hγ : ∀ i, 0 < γ i) (S : Fin m → Set V)
    (hS : ∀ i, inheritedType (S i) = ω ^ γ i)
    (hanti : ∀ i, GraphIndependent (pathComparability p) (S i)) :
    ∃ A ⊆ ⋃ i, S i, GraphIndependent (pathComparability p) A ∧
      ∀ i, inheritedType (A ∩ S i) = ω ^ γ i := by
  classical
  let U := ⋃ i, S i
  let Pre (v : V) : Set V := {w ∈ U | PathAncestor p w v}
  let loc (w : U) : Fin m := (mem_iUnion.mp w.property).choose
  have hloc (w : U) : w.1 ∈ S (loc w) := (mem_iUnion.mp w.property).choose_spec
  let label (v : V) (w : Pre v) : Fin m := loc ⟨w.1, w.property.1⟩
  have hinj (v : V) : Function.Injective (label v) := by
    intro a b heq
    apply Subtype.ext
    have ha := hloc ⟨a.1, a.property.1⟩
    have hb := hloc ⟨b.1, b.property.1⟩
    change a.1 ∈ S (label v a) at ha
    change b.1 ∈ S (label v b) at hb
    rw [← heq] at hb
    rcases PathAncestor.predecessor_comparable a.property.2 b.property.2 with h | h | h
    · exact h
    · exact False.elim (hanti _ ha hb (Or.inl h))
    · exact False.elim (hanti _ ha hb (Or.inr h))
  have hfinite (v : V) : (Pre v).Finite := Finite.of_injective (label v) (hinj v)
  let depth (v : V) := (Pre v).ncard
  have hbound (v : V) : depth v ≤ m := by
    simpa only [depth, Nat.card_coe_set_eq, Nat.card_fin] using
      Nat.card_le_card_of_injective (label v) (hinj v)
  let anc (v w : V) : Prop := v ∈ U ∧ w ∈ U ∧ PathAncestor p v w
  have hdepth {v w : V} (h : anc v w) : depth v < depth w := by
    apply Set.ncard_lt_ncard _ (hfinite w)
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      refine ⟨hz.1, hz.2.1.trans h.2.2.1, ?_⟩
      exact ne_of_lt ((hz.2.length_lt hp).trans (h.2.2.length_lt hp)) ∘ congrArg (fun a ↦ (p a).length)
    · intro heq
      have hv : v ∈ Pre w := ⟨h.1, h.2.2⟩
      have hv' : v ∈ Pre v := heq ▸ hv
      exact hv'.2.2 rfl
  have huniq {v w z : V} (heq : depth v = depth w) (hv : anc v z) (hw : anc w z) : v = w := by
    rcases PathAncestor.predecessor_comparable hv.2.2 hw.2.2 with h | h | h
    · exact h
    · exact False.elim (heq.not_lt (hdepth ⟨hv.1, hw.1, h⟩))
    · exact False.elim (heq.symm.not_lt (hdepth ⟨hw.1, hv.1, h⟩))
  have hthin (i : Fin m) : ∃ n : ℕ, inheritedType (S i ∩ {v | depth v = n}) = ω ^ γ i := by
    let L (n : ℕ) := S i ∩ {v | depth v = n}
    have hcover : (⋃ n ∈ Finset.range (m+1), L n) = S i := by
      ext v
      simp only [mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨n, hn, hv⟩ ↦ hv.1, fun hv ↦ ⟨depth v, Nat.lt_succ_of_le (hbound v), hv, rfl⟩⟩
    obtain ⟨n, _, hn⟩ := omega_power_finite_cover (γ i) (Finset.range (m+1)) L (hcover ▸ hS i)
    exact ⟨n, hn⟩
  choose rank hrank using hthin
  let L (i : Fin m) := S i ∩ {v | depth v = rank i}
  obtain ⟨A, hA, hAanti, hAfull⟩ := glue_fixed_depth anc depth hdepth huniq m rank γ hγ
    Finset.univ L (fun i _ ↦ hrank i) (fun _ _ _ hv ↦ hv.2)
  have hAU : A ⊆ U := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := mem_iUnion₂.mp (hA hv)
    exact mem_iUnion.mpr ⟨i, hvi.1⟩
  refine ⟨A, hAU, ?_, ?_⟩
  · intro v w hv hw h
    exact h.elim (fun h ↦ hAanti v hv w hw ⟨hAU hv, hAU hw, h⟩)
      (fun h ↦ hAanti w hw v hv ⟨hAU hw, hAU hv, h⟩)
  · intro i
    apply le_antisymm ((Ordinal.type_mono inter_subset_right).trans (hS i).le)
    rw [← hAfull i (Finset.mem_univ _)]
    exact Ordinal.type_mono (fun _ hv ↦ ⟨hv.1, hv.2.1⟩)

end ForestGluing

#print axioms glue_finite_power_antichains

end Erdos601
