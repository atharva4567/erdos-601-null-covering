import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.Minimal
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Countable
import Mathlib.Data.Prod.Lex
import Mathlib.SetTheory.Ordinal.Principal

/-! Cone splitting and first crossings in trees of partial order embeddings.
Functions represent their restrictions to the given level domains. -/

namespace Erdos601.KernelCones
open Set Order

section Fresh
variable {X : Type*} [LinearOrder X] [SuccOrder X] [NoMaxOrder X]

/-- A consecutive omega interval may be thinned in place, fixing its exterior. -/
theorem fresh_maps (a : X) :
    ∃ p : ℕ → X, StrictMono p ∧ p 0 = a ∧
      ∃ F : (ℕ → Bool) → X → X, (∀ r, StrictMono (F r)) ∧
        (∀ r x, x ∉ range p → F r x = x) ∧
        ∀ r n, F r (p n) = p (2*n + (r n).toNat) := by
  classical
  let p : ℕ → X := Nat.rec (motive := fun _ ↦ X) a (fun _ y ↦ succ y)
  have ps (n : ℕ) : p (n+1) = succ (p n) := rfl
  have pm : StrictMono p := strictMono_nat_of_lt_succ (fun n ↦ lt_succ (p n))
  have outside (x : X) (hx : x ∉ range p) (n : ℕ) (h : p n < x) :
      ∀ m, p m < x := by
    intro m
    induction m with
    | zero => exact (pm.monotone (Nat.zero_le n)).trans_lt h
    | succ m ih =>
      exact lt_of_le_of_ne (by rw [ps]; exact succ_le_of_lt ih)
        (fun he ↦ hx ⟨m+1, he⟩)
  let F : (ℕ → Bool) → X → X := fun r x ↦
    @ite X (x ∈ range p) (Classical.propDecidable _)
      (p (2 * Function.invFun p x + (r (Function.invFun p x)).toNat)) x
  have hin (r : ℕ → Bool) (n : ℕ) : F r (p n) = p (2*n + (r n).toNat) := by
    have h : p n ∈ range p := ⟨n, rfl⟩
    simp only [F, if_pos h, Function.leftInverse_invFun pm.injective n]
  have hout (r : ℕ → Bool) (x : X) (h : x ∉ range p) : F r x = x := by
    simp only [F, if_neg h]
  refine ⟨p, pm, rfl, F, ?_, hout, hin⟩
  intro r x y hxy
  by_cases hx : x ∈ range p
  · obtain ⟨n, rfl⟩ := hx
    rw [hin]
    by_cases hy : y ∈ range p
    · obtain ⟨m, rfl⟩ := hy
      rw [hin]
      have hnm := pm.lt_iff_lt.mp hxy
      apply pm
      cases r n <;> cases r m <;> simp <;> omega
    · rw [hout r y hy]
      exact outside y hy n hxy _
  · rw [hout r x hx]
    by_cases hy : y ∈ range p
    · obtain ⟨m, rfl⟩ := hy
      rw [hin]
      exact hxy.trans_le (pm.monotone (by omega))
    · rwa [hout r y hy]

end Fresh

section Embeddings
variable {I X : Type*} [LinearOrder I] [LinearOrder X]
    (A : I → Set X) (K : I → Set (X → X))

omit [LinearOrder I] in
/-- To be extendible to each individual earlier argument already forces
pointwise noncontraction, even when the current domain has gaps. -/
theorem noncontracting [WellFoundedLT X]
    (inc : ∀ i t, t ∈ K i → StrictMonoOn t (A i))
    (extend : ∀ i t, t ∈ K i → ∀ y : X, ∃ j u, u ∈ K j ∧
      A i ⊆ A j ∧ EqOn u t (A i) ∧ y ∈ A j)
    (x : X) : ∀ i t, t ∈ K i → x ∈ A i → x ≤ t x := by
  have wf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  induction x using wf.induction with
  | h x ih =>
    intro i t ht hx
    by_contra! hlt
    obtain ⟨j, u, hu, hij, he, hy⟩ := extend i t ht (t x)
    have h := (ih (t x) hlt j u hu hy).trans_lt (inc j u hu hy (hij hx) hlt)
    exact h.ne (he hx).symm

/-- Every given node has a common strictly higher level of continuum many
extensions. Distinct choices disagree on an argument of that level. -/
theorem cone_splits [SuccOrder X] [NoMaxOrder X]
    (mono : Monotone A)
    (bounded : ∀ i, ∃ a, ∀ x ∈ A i, x < a)
    (cover : ∀ i, ∀ p : ℕ → X, ∃ j > i, range p ⊆ A j)
    (inc : ∀ i t, t ∈ K i → StrictMonoOn t (A i))
    (extend : ∀ i t, t ∈ K i → ∀ j > i, ∃ u ∈ K j, EqOn u t (A i))
    (thin : ∀ j u, u ∈ K j → ∀ f : X → X, StrictMono f → MapsTo f (A j) (A j) →
      ∃ v ∈ K j, EqOn v (u ∘ f) (A j))
    (i : I) (t : X → X) (ht : t ∈ K i) :
    ∃ j > i, ∃ b : (ℕ → Bool) → X → X,
      (∀ r, b r ∈ K j ∧ EqOn (b r) t (A i)) ∧
      ∀ r s, r ≠ s → ∃ x ∈ A j, b r x ≠ b s x := by
  classical
  obtain ⟨a, ha⟩ := bounded i
  obtain ⟨p, pm, hp, F, hm, hout, hin⟩ := fresh_maps a
  obtain ⟨j, hij, hc⟩ := cover i p
  obtain ⟨u, hu, he⟩ := extend i t ht j hij
  have hpj (n : ℕ) : p n ∈ A j := hc ⟨n, rfl⟩
  have hf (r : ℕ → Bool) : MapsTo (F r) (A j) (A j) := by
    intro x hx
    by_cases h : x ∈ range p
    · obtain ⟨n, rfl⟩ := h
      rw [hin]
      exact hpj _
    · rwa [hout r x h]
  choose b hb heq using fun r ↦ thin j u hu (F r) (hm r) (hf r)
  refine ⟨j, hij, b, fun r ↦ ⟨hb r, ?_⟩, ?_⟩
  · intro x hx
    have hn : x ∉ range p := by
      rintro ⟨n, rfl⟩
      exact (ha _ hx).not_ge (hp ▸ pm.monotone (Nat.zero_le n))
    exact (heq r (mono hij.le hx)).trans ((congrArg u (hout r x hn)).trans (he hx))
  · intro r s hrs
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hrs
    refine ⟨p n, hpj n, ?_⟩
    rw [heq r (hpj n), heq s (hpj n), Function.comp_apply, Function.comp_apply,
      hin, hin]
    intro h
    have hidx := pm.injective ((inc j u hu).injOn (hpj _) (hpj _) h)
    have hbit := Nat.add_left_cancel hidx
    cases hr : r n <;> cases hs : s n <;> simp [hr, hs] at hn hbit

end Embeddings

section Record
open Ordinal
variable {I : Type*} {θ : Ordinal}

/-- At a step adding a new largest argument the possible values there
are cofinal in the target ordinal, even with the whole old map fixed. -/
theorem record_values (principal : IsPrincipal (· + ·) θ)
    (A : I → Set (Iio θ)) (K : I → Set (Iio θ → Iio θ))
    (inc : ∀ i t, t ∈ K i → StrictMonoOn t (A i))
    (extend : ∀ i t, t ∈ K i → ∀ y : Iio θ, ∃ j u, u ∈ K j ∧
      A i ⊆ A j ∧ EqOn u t (A i) ∧ y ∈ A j)
    (thin : ∀ j u, u ∈ K j → ∀ i, ∀ f : Iio θ → Iio θ, StrictMono f →
      MapsTo f (A i) (A j) → ∃ v ∈ K i, EqOn v (u ∘ f) (A i))
    (i j : I) (x : Iio θ) (step : A j = insert x (A i))
    (recHigh : ∀ y ∈ A i, y < x) (t : Iio θ → Iio θ) (ht : t ∈ K i)
    (γ : Iio θ) : ∃ v ∈ K j, EqOn v t (A i) ∧ γ ≤ v x := by
  let shift : Iio θ → Iio θ := fun y ↦ ⟨γ.val + y.val, principal γ.property y.property⟩
  let f : Iio θ → Iio θ := fun y ↦ if y < x then y else shift y
  have fixed (y) (hy : y ∈ A i) : f y = y := if_pos (recHigh y hy)
  have mono : StrictMono f := by
    intro y z hyz
    by_cases hz : z < x
    · simpa only [f, if_pos hz, if_pos (hyz.trans hz)] using hyz
    simp only [f, if_neg hz]
    split
    · exact hyz.trans_le (show z.val ≤ γ.val + z.val from le_add_self)
    · exact show γ.val + y.val < γ.val + z.val from
        add_lt_add_right (show y.val < z.val from hyz) γ.val
  obtain ⟨k, u, hu, hsub, hold, hx⟩ := extend i t ht (f x)
  have maps : MapsTo f (A j) (A k) := by
    rw [step]
    rintro y (rfl | hy)
    · exact hx
    · rw [fixed y hy]
      exact hsub hy
  obtain ⟨v, hv, he⟩ := thin k u hu j f mono maps
  rw [step] at he
  refine ⟨v, hv, ?_, ?_⟩
  · intro y hy
    rw [he (mem_insert_of_mem x hy), Function.comp_apply, fixed y hy, hold hy]
  · rw [he (mem_insert x _), Function.comp_apply]
    refine le_trans ?_ (noncontracting A K inc extend (f x) k u hu hx)
    simp only [f, if_neg (lt_irrefl x)]
    exact show γ.val ≤ γ.val + x.val from le_self_add

end Record

/-- A tail of an omega-sum of identical blocks can be moved past any
specified finite block without disturbing any earlier point. -/
theorem raise_tail {X : Type*} [LinearOrder X] (cut : ℕ ×ₗ X) (n : ℕ) :
    ∃ f : (ℕ ×ₗ X) → (ℕ ×ₗ X), StrictMono f ∧
      (∀ x < cut, f x = x) ∧ ∀ x ≥ cut, n < (ofLex (f x)).1 := by
  let shift := fun x : ℕ ×ₗ X ↦ toLex ((ofLex x).1 + (n+1), (ofLex x).2)
  have hshift : StrictMono shift := by
    intro x y h
    rw [Prod.Lex.lt_iff] at h
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl (Nat.add_lt_add_right h _)
    · exact Or.inr ⟨congrArg (· + (n+1)) h, h'⟩
  have hinc (x : ℕ ×ₗ X) : x < shift x := by
    apply Prod.Lex.lt_iff.mpr
    exact Or.inl (Nat.lt_add_of_pos_right (Nat.succ_pos n))
  refine ⟨fun x ↦ if x < cut then x else shift x, ?_, fun _ h ↦ if_pos h, ?_⟩
  · intro x y h
    by_cases hy : y < cut
    · simpa only [if_pos hy, if_pos (h.trans hy)] using h
    simp only [if_neg hy]
    split
    · exact h.trans (hinc y)
    · exact hshift h
  · intro x hx
    simp only [if_neg (not_lt.mpr hx)]
    change n < (ofLex x).1 + (n+1)
    omega

/-- Each larger value below the cap can be reached by pushing a fresh
image up while fixing every earlier image of the partial map. -/
theorem raise_fresh {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (B : Set Y) (z : Y) (hB : ∀ y ∈ B, y < z)
    (u : Y → ℕ ×ₗ X) (hu : StrictMonoOn u (insert z B)) (n : ℕ) :
    ∃ f : (ℕ ×ₗ X) → (ℕ ×ₗ X), StrictMono f ∧
      EqOn (f ∘ u) u B ∧ n < (ofLex (f (u z))).1 := by
  obtain ⟨f, hf, hold, hnew⟩ := raise_tail (u z) n
  refine ⟨f, hf, ?_, hnew _ le_rfl⟩
  intro y hy
  exact hold _ (hu (mem_insert_of_mem _ hy) (mem_insert _ _) (hB _ hy))

/-- First crossings at a fixed threshold form an antichain. If the thresholds
are individually dense but jointly impossible their first crossings are dense. -/
theorem first_crossings {T : Type*} [PartialOrder T] [WellFoundedLT T]
    (tree : ∀ x y z : T, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    (D : ℕ → Set T) (up : ∀ n, IsUpperSet (D n))
    (dense : ∀ t n, ∃ u ≥ t, u ∈ D n)
    (miss : ∀ t, ∃ n, t ∉ D n) :
    ∃ B : ℕ → Set T,
      (∀ n, ∀ x ∈ B n, ∀ y ∈ B n, x ≤ y → x = y) ∧
      ∀ t, ∃ n, ∃ u ∈ B n, t ≤ u := by
  refine ⟨fun n ↦ {x | Minimal (· ∈ D n) x}, ?_, ?_⟩
  · intro n x hx y hy h
    exact le_antisymm h (hy.2 hx.1 h)
  · intro t
    obtain ⟨n, hn⟩ := miss t
    obtain ⟨u, htu, hu⟩ := dense t n
    obtain ⟨v, hvu, hv⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D n) u hu
    refine ⟨n, v, hv, ?_⟩
    exact (tree t v u htu hvu).resolve_right (fun h ↦ hn (up n h hv.1))

/-- Dense unions in a dense family of cones can be combined, since first
roots are comparable below any common upper bound. -/
theorem paste_cones {T : Type*} [PartialOrder T] [WellFoundedLT T]
    (tree : ∀ x y z : T, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    (R : Set T) (dense : ∀ t, ∃ u ≥ t, u ∈ R)
    (localB : ∀ r ∈ R, ∃ B : ℕ → Set T,
      (∀ n, ∀ x ∈ B n, r ≤ x) ∧
      (∀ n, ∀ x ∈ B n, ∀ y ∈ B n, x ≤ y → x = y) ∧
      ∀ t ≥ r, ∃ n, ∃ u ∈ B n, t ≤ u) :
    ∃ B : ℕ → Set T,
      (∀ n, ∀ x ∈ B n, ∀ y ∈ B n, x ≤ y → x = y) ∧
      ∀ t, ∃ n, ∃ u ∈ B n, t ≤ u := by
  classical
  choose B hb ha hd using localB
  refine ⟨fun n ↦ {x | ∃ r : T, ∃ h : Minimal (· ∈ R) r, x ∈ B r h.1 n}, ?_, ?_⟩
  · rintro n x ⟨r, hr, hx⟩ y ⟨s, hs, hy⟩ hxy
    have hrs : r = s := by
      rcases tree r s y ((hb r hr.1 n x hx).trans hxy) (hb s hs.1 n y hy) with h | h
      · exact le_antisymm h (hs.2 hr.1 h)
      · exact le_antisymm (hr.2 hs.1 h) h
    subst s
    exact ha r hr.1 n x hx y hy hxy
  · intro t
    obtain ⟨u, htu, hu⟩ := dense t
    obtain ⟨r, hru, hr⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ R) u hu
    obtain ⟨n, v, hv, huv⟩ := hd r hr.1 u hru
    exact ⟨n, v, ⟨r, hr, hv⟩, htu.trans huv⟩

end Erdos601.KernelCones

#print axioms Erdos601.KernelCones.fresh_maps
#print axioms Erdos601.KernelCones.noncontracting
#print axioms Erdos601.KernelCones.cone_splits
#print axioms Erdos601.KernelCones.raise_tail
#print axioms Erdos601.KernelCones.raise_fresh
#print axioms Erdos601.KernelCones.first_crossings
#print axioms Erdos601.KernelCones.paste_cones
#print axioms Erdos601.KernelCones.record_values
