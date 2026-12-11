import Erdos601CohenRows
import Mathlib.Data.Set.Finite.Lattice

/-! ccc transfer for finite powers, and the finite conflicts in the
Cohen product. Conditions are ordered with stronger conditions smaller. -/
namespace Erdos601.CohenProduct
open Set Erdos601.CohenRows

variable {P I V : Type*} [Preorder P]

def Compatible (p q : P) := ∃ t, t ≤ p ∧ t ≤ q

def CCC (P : Type*) [Preorder P] :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, Compatible p q → p = q) → A.Countable

def possible (R : I → P → Prop) (p : P) := {i | ∃ q ≤ p, R i q}

/-- A single strengthening keeps uncountably many options available
below every further condition. No density bound on P is involved. -/
theorem ccc_many (cc : CCC P) (R : I → P → Prop)
    (mono : ∀ i q, R i q → ∀ t ≤ q, R i t) (p : P)
    (big : ¬(possible R p).Countable) :
    ∃ q ≤ p, ∀ t ≤ q, ¬(possible R t).Countable := by
  classical
  by_contra! bad
  let D := {q | q ≤ p ∧ (possible R q).Countable}
  let A := {S : Set P | S ⊆ D ∧ ∀ x ∈ S, ∀ y ∈ S, Compatible x y → x = y}
  obtain ⟨S,hs,maxS⟩ := zorn_subset A (by
    intro C hc chain
    refine ⟨⋃₀ C,⟨sUnion_subset fun T ht ↦ (hc ht).1,?_⟩,fun _ h ↦ subset_sUnion_of_mem h⟩
    intro x hx y hy c
    obtain ⟨U,hu,xu⟩ := mem_sUnion.mp hx
    obtain ⟨W,hw,yw⟩ := mem_sUnion.mp hy
    rcases chain.total hu hw with sub | sub
    · exact (hc hw).2 x (sub xu) y yw c
    · exact (hc hu).2 x xu y (sub yw) c)
  change S ⊆ D ∧ _ at hs
  apply big
  apply ((cc S hs.2).biUnion (fun q hq ↦ (hs.1 hq).2)).mono
  rintro i ⟨q,hq,rq⟩
  obtain ⟨t,ht,hsmall⟩ := bad q hq
  by_cases ex : ∃ s ∈ S, Compatible t s
  · obtain ⟨s,hs',u,ut,us⟩ := ex
    exact mem_iUnion₂.mpr ⟨s,hs',u,us,mono _ _ rq u (ut.trans ht)⟩
  have hin : insert t S ∈ A := by
    refine ⟨insert_subset ⟨ht.trans hq,hsmall⟩ hs.1,?_⟩
    rintro x (rfl | hx) y (rfl | hy) c
    · rfl
    · exact (ex ⟨_,hy,c⟩).elim
    · obtain ⟨u,hu,hv⟩ := c
      exact (ex ⟨_,hx,u,hv,hu⟩).elim
    · exact hs.2 _ hx _ hy c
  exact (ex ⟨t,maxS hin (subset_insert _ _) (mem_insert _ _),t,le_rfl,le_rfl⟩).elim

variable [LinearOrder I] [LinearOrder V]

/-- A certificate for an ordered copy in a named set. At successors the
outer set of pieces may vary with the eventual generic filter. -/
def Cert (I : Type*) [LinearOrder I] (R : V → P → Prop) :
    ℕ → Set V → P → Prop
  | 0, B, p => ∃ x ∈ B, R x p
  | n+1, B, p => ∃ U : Set I, ∃ b : I → Set V,
      (∀ i ∈ U, b i ⊆ B) ∧
      (∀ i ∈ U, ∀ j ∈ U, i < j → ∀ x ∈ b i, ∀ y ∈ b j, x < y) ∧
      ∀ t ≤ p, ¬(possible (fun i q ↦ i ∈ U ∧ Cert I R n (b i) q) t).Countable

theorem cert_mono (R : V → P → Prop)
    (mono : ∀ i q, R i q → ∀ t ≤ q, R i t) (n : ℕ) (B : Set V)
    (q : P) (h : Cert I R n B q) : ∀ t ≤ q, Cert I R n B t := by
  intro t ht
  cases n with
  | zero =>
    obtain ⟨x,hx,e⟩ := h
    exact ⟨x,hx,mono _ _ e _ ht⟩
  | succ n =>
    obtain ⟨U,b,sub,ord,many⟩ := h
    exact ⟨U,b,sub,ord,fun u hu ↦ many u (hu.trans ht)⟩

theorem ccc_power (cc : CCC P) (R : V → P → Prop)
    (mono : ∀ i q, R i q → ∀ t ≤ q, R i t) (n : ℕ)
    (p : P) (B : Set V) (h : Power I n B) (sub : B ⊆ possible R p) :
    ∃ q ≤ p, Cert I R n B q := by
  induction n generalizing B with
  | zero =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨q,hq,rq⟩ := sub hx
    exact ⟨q,hq,x,hx,rq⟩
  | succ n ih =>
    obtain ⟨U,hu,b,hb,ord⟩ := h
    let S := fun i q ↦ i ∈ U ∧ Cert I R n (b i) q
    have inc : U ⊆ possible S p := by
      intro i hi
      obtain ⟨q,hq,cert⟩ := ih _ (hb i hi).2 ((hb i hi).1.trans sub)
      exact ⟨q,hq,hi,cert⟩
    obtain ⟨q,hq,good⟩ := ccc_many cc S
      (fun i s hs t ht ↦ ⟨hs.1,cert_mono R mono _ _ s hs.2 t ht⟩) p
      (fun hc ↦ hu (hc.mono inc))
    exact ⟨q,hq,U,b,fun i hi ↦ (hb i hi).1,ord,good⟩

theorem ccc_hit (cc : CCC P) (R : V → P → Prop)
    (mono : ∀ i q, R i q → ∀ t ≤ q, R i t)
    (cell : I → Set V) (n : ℕ) (p : P) (h : Hit cell n (possible R p)) :
    ∃ q ≤ p, ∀ t ≤ q, ¬(possible (fun i s ↦ Cert I R n (cell i) s) t).Countable := by
  apply ccc_many cc _ (fun _ _ h ↦ cert_mono R mono _ _ _ h)
  intro small
  apply h
  apply small.mono
  intro i hi
  obtain ⟨q,hq,cert⟩ := ccc_power cc R mono n p _ hi inter_subset_left
  refine ⟨q,hq,?_⟩
  cases n with
  | zero =>
    obtain ⟨x,hx,e⟩ := cert
    exact ⟨x,hx.2,e⟩
  | succ n =>
    obtain ⟨U,b,hb,ord,many⟩ := cert
    exact ⟨U,b,fun j hj ↦ (hb j hj).trans inter_subset_right,ord,many⟩

section Conflicts
variable {K J W : Type*}

/-- A trace can fail because a fixed path condition touches its petal,
because the path uses a vertex reserved by its petal, or because the
path decision already mentions one of its proposed late addresses. -/
theorem free_trace [Infinite J] (path : Finset W) (used : Finset K)
    (petal : J → Set K) (reserved : J → Set W) (addr : J → W → K)
    (pd : ∀ k, ∀ i, k ∈ petal i → ∀ j, k ∈ petal j → i = j)
    (rd : ∀ v ∈ path, ∀ i, v ∈ reserved i → ∀ j, v ∈ reserved j → i = j)
    (dist : ∀ v ∈ path, Function.Injective (fun i ↦ addr i v)) :
    ∃ i, (∀ k ∈ used, k ∉ petal i) ∧
      ∀ v ∈ path, v ∉ reserved i ∧ addr i v ∉ used := by
  classical
  let A := ⋃ k ∈ (used : Set K), {i | k ∈ petal i}
  let B := ⋃ v ∈ (path : Set W), {i | v ∈ reserved i}
  let C := ⋃ v ∈ (path : Set W), {i | addr i v ∈ used}
  have fa : A.Finite := (Finset.finite_toSet used : (used : Set K).Finite).biUnion (fun k _ ↦
    Set.Subsingleton.finite (fun i hi j hj ↦ pd k i hi j hj))
  have fb : B.Finite := (Finset.finite_toSet path : (path : Set W).Finite).biUnion (fun v hv ↦
    Set.Subsingleton.finite (fun i hi j hj ↦ rd v hv i hi j hj))
  have fc : C.Finite := (Finset.finite_toSet path : (path : Set W).Finite).biUnion (fun v hv ↦
    used.finite_toSet.preimage (dist v hv).injOn)
  obtain ⟨i,hi⟩ := ((fa.union fb).union fc).exists_notMem
  refine ⟨i,fun k hk h ↦ hi (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨k,hk,h⟩))),?_⟩
  exact fun v hv ↦ ⟨fun h ↦ hi (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨v,hv,h⟩))),
    fun h ↦ hi (Or.inr (mem_iUnion₂.mpr ⟨v,hv,h⟩))⟩

/-- Extend a finite partial bit assignment at simultaneous fresh
coordinates. The desired bit is allowed to depend on the vertex. -/
theorem assign_marks (path : Finset W) (f : W → K) (inj : Function.Injective f)
    (p : K → Option Bool) (fin : {k | p k ≠ none}.Finite)
    (fresh : ∀ v ∈ path, p (f v) = none) (bits : W → Bool) :
    ∃ q : K → Option Bool, {k | q k ≠ none}.Finite ∧
      (∀ k b, p k = some b → q k = some b) ∧ ∀ v ∈ path, q (f v) = some (bits v) := by
  classical
  let q := fun k ↦ if h : ∃ v ∈ path, f v = k then some (bits h.choose) else p k
  refine ⟨q,(fin.union (path.finite_toSet.image f)).subset ?_,?_,?_⟩
  · intro k hk
    by_cases h : ∃ v ∈ path, f v = k
    · exact Or.inr h
    · exact Or.inl (show p k ≠ none by simpa [q,h] using hk)
  · intro k b h
    have neg : ¬ ∃ v ∈ path, f v = k := by
      rintro ⟨v,hv,rfl⟩
      rw [fresh v hv] at h
      contradiction
    simp [q,neg,h]
  · intro v hv
    have h : ∃ w ∈ path, f w = f v := ⟨v,hv,rfl⟩
    simp only [q,dif_pos h,inj h.choose_spec.2]

end Conflicts

section Rows
variable {K W : Type*} [LinearOrder K]

def Late (anc : W → W → Prop) (mark : Set W) (idx row : W → K) : Set W :=
  {x | row x ≤ idx x ∧ x ∈ mark ∧
    ∀ y, anc y x → row x ≤ idx y → y ∉ mark}

theorem late_edge (anc : W → W → Prop) (mark : Set W) (idx row : W → K)
    {x y : W} (hx : x ∈ Late anc mark idx row) (hy : y ∈ Late anc mark idx row)
    (edge : anc y x) : row y ≤ idx y ∧ idx y < row x := by
  exact ⟨hy.1,lt_of_not_ge (fun h ↦ hx.2.2 y edge h hy.2.1)⟩

theorem late_independent (anc : W → W → Prop) (mark : Set W) (idx row : W → K)
    (A : Set W) (sub : A ⊆ Late anc mark idx row)
    (safe : ∀ x ∈ A, ∀ y ∈ A, row y ≤ idx y → idx y < row x → ¬anc y x) :
    ∀ x ∈ A, ∀ y ∈ A, ¬anc y x := by
  intro x hx y hy e
  obtain ⟨lo,hi⟩ := late_edge anc mark idx row (sub hx) (sub hy) e
  exact safe x hx y hy lo hi e
end Rows
end Erdos601.CohenProduct
#print axioms Erdos601.CohenProduct.ccc_many
#print axioms Erdos601.CohenProduct.cert_mono
#print axioms Erdos601.CohenProduct.ccc_power
#print axioms Erdos601.CohenProduct.ccc_hit
#print axioms Erdos601.CohenProduct.free_trace
#print axioms Erdos601.CohenProduct.assign_marks
#print axioms Erdos601.CohenProduct.late_edge
#print axioms Erdos601.CohenProduct.late_independent
