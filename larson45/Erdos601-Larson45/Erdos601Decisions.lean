import Erdos601Adaptive

/-! Protected reservoirs with fixed background and optional commitments.
The preservation criterion uses bounded predensity, without forcing names. -/
namespace Erdos601.Decisions
open Set Erdos601.Adaptive
universe u v w
variable {V : Type u} [LinearOrder V] [WellFoundedLT V] {I : Type v}

def live (G : SimpleGraph V) (a b R : Set V) : Prop :=
  inheritedType (R \ (closed G a ∪ b)) = threshold

structure Cond (G : SimpleGraph V) (bg : Set (Set V)) (R : I → Set V) where
  a : Set V
  b : Set V
  l : Set I
  ca : a.Countable
  cb : b.Countable
  cl : l.Countable
  dis : Disjoint a b
  ind : GraphIndependent G a
  back : ∀ U ∈ bg, live G a b U
  keep : ∀ i ∈ l, live G a b (R i)

variable {G : SimpleGraph V} {bg : Set (Set V)} {R : I → Set V}
local notation "Q" => Cond G bg R

instance : LE (Cond G bg R) := ⟨fun p q ↦ q.a ⊆ p.a ∧ q.b ⊆ p.b ∧ q.l ⊆ p.l⟩

theorem chain {p q r : Q} (h : p ≤ q) (k : q ≤ r) : p ≤ r :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.trans h.2.2⟩

theorem cut {a b U : Set V} (h : live G a b U) {C : Set V} (hc : C.Countable) :
    live G a (b ∪ C) U := by
  have e : (U \ (closed G a ∪ (b ∪ C))) ∪ ((U \ (closed G a ∪ b)) ∩ C) =
      U \ (closed G a ∪ b) := by
    ext; simp only [mem_union,mem_sdiff,mem_inter_iff]; tauto
  exact (full_union _ _ (e.symm ▸ (show inheritedType (U \ (closed G a ∪ b)) =
    threshold from h) : inheritedType
      ((U \ (closed G a ∪ (b ∪ C))) ∪ ((U \ (closed G a ∪ b)) ∩ C)) = threshold)).resolve_right
    (small_ne (hc.mono inter_subset_right))

def Decides (q : Q) (C : Set V) (J : Set I) : Prop :=
  C ⊆ q.a ∪ q.b ∧ ∀ i ∈ J, live G q.a q.b (R i) → i ∈ q.l

theorem decide (p : Q) {C : Set V} {J : Set I} (hc : C.Countable) (hj : J.Countable) :
    ∃ q ≤ p, Decides q C J := by
  classical
  let B := p.b ∪ (C \ p.a)
  let L := {i ∈ J | live G p.a B (R i)}
  have hC : (C \ p.a).Countable := hc.mono sdiff_subset
  have hd : Disjoint p.a B := by
    apply disjoint_left.mpr
    rintro x hx (hb | he)
    · exact disjoint_left.mp p.dis hx hb
    · exact he.2 hx
  have hl : ∀ i ∈ p.l ∪ L, live G p.a B (R i) := by
    rintro i (h | h)
    · exact cut (p.keep i h) hC
    · exact h.2
  let q : Q := ⟨p.a,B,p.l ∪ L,p.ca,p.cb.union hC,
    p.cl.union (hj.mono (fun _ h ↦ h.1)),hd,p.ind,fun U h ↦ cut (p.back U h) hC,hl⟩
  refine ⟨q,⟨Subset.rfl,subset_union_left,subset_union_left⟩,?_,fun i hi h ↦ Or.inr ⟨hi,h⟩⟩
  intro x hx
  by_cases h : x ∈ p.a
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hx,h⟩)

theorem live_of_extension (top : ∀ U : Set V, inheritedType U ≤ threshold)
    {p q : Q} (e : q ≤ p) {U : Set V} (h : live G q.a q.b U) : live G p.a p.b U := by
  have sub : U \ (closed G q.a ∪ q.b) ⊆ U \ (closed G p.a ∪ p.b) := by
    rintro x ⟨hx,hn⟩
    refine ⟨hx,fun bad ↦ hn ?_⟩
    rcases bad with ⟨y,hy,ha⟩ | hb
    · exact Or.inl ⟨y,e.1 hy,ha⟩
    · exact Or.inr (e.2.1 hb)
  exact le_antisymm (top _) (le_trans (le_of_eq (Eq.symm h)) (Ordinal.type_mono sub))

theorem absorbs (top : ∀ U : Set V, inheritedType U ≤ threshold)
    {C : Set V} {J : Set I} {p q : Q} (dec : Decides q C J)
    (v : p.a ∪ p.b ⊆ C) (j : p.l ⊆ J) (com : ∃ t : Q, t ≤ p ∧ t ≤ q) : q ≤ p := by
  obtain ⟨t,h,k⟩ := com
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (dec.1 (v (Or.inl hx))).resolve_right
      (fun hb ↦ disjoint_left.mp t.dis (h.1 hx) (k.2.1 hb))
  · intro x hx
    exact (dec.1 (v (Or.inr hx))).resolve_left
      (fun ha ↦ disjoint_left.mp t.dis (k.1 ha) (h.2.1 hx))
  · intro i hi
    exact dec.2 i (j hi) (live_of_extension top k (t.keep i (h.2.2 hi)))

variable {K : Type w} [LinearOrder K]

/-- Every countable sequence of dense tests with ordinal readings has a
bounded part predense below one strengthening of any starting condition. -/
def Preserves (P : Type*) [LE P] (A : Type*) [LinearOrder A] : Prop :=
  ∀ (D : ℕ → Set P) (f : ℕ → P → A), (∀ n p, ∃ q ≤ p, q ∈ D n) →
    ∀ p : P, ∃ q ≤ p, ∃ δ : A, ∀ t ≤ q, ∀ n, ∃ s ∈ D n, f n s ≤ δ ∧ ∃ r, r ≤ s ∧ r ≤ t

def Distributive (P : Type*) [LE P] : Prop :=
  ∀ D : ℕ → Set P, (∀ n p, ∃ q ≤ p, q ∈ D n) →
    (∀ n p q, q ≤ p → p ∈ D n → q ∈ D n) → ∀ p : P, ∃ q ≤ p, ∀ n, q ∈ D n

theorem bounded [Uncountable K] (small : ∀ δ : K, (Iic δ).Countable)
    {A : Set K} (ha : A.Countable) : ∃ δ : K, ∀ x ∈ A, x ≤ δ := by
  obtain ⟨δ,_,hd⟩ := Set.not_subset.mp
    (fun h ↦ not_countable_univ ((ha.biUnion (fun i _ ↦ small i)).mono h))
  exact ⟨δ,fun x hx ↦ le_of_not_ge (fun h ↦ hd (mem_iUnion₂.mpr ⟨x,hx,h⟩))⟩

theorem preservation_implies_distributivity [Uncountable K]
    (small : ∀ δ : K, (Iic δ).Countable) (cv : V ↪ K) (ci : I ↪ K)
    (top : ∀ U : Set V, inheritedType U ≤ threshold) (pres : Preserves Q K) :
    Distributive Q := by
  intro D dense down p
  have bounds (s : Q) := bounded small (((s.ca.union s.cb).image cv).union (s.cl.image ci))
  choose f hf using bounds
  obtain ⟨q,hq,δ,h⟩ := pres D (fun _ ↦ f) dense p
  obtain ⟨t,ht,hd⟩ := decide q ((small δ).preimage cv.injective) ((small δ).preimage ci.injective)
  refine ⟨t,chain ht hq,fun n ↦ ?_⟩
  obtain ⟨s,hs,le,com⟩ := h t ht n
  exact down n s t (absorbs top hd
    (fun x hx ↦ (hf s _ (Or.inl ⟨x,hx,rfl⟩)).trans le)
    (fun i hi ↦ (hf s _ (Or.inr ⟨i,hi,rfl⟩)).trans le) com) hs

end Erdos601.Decisions
#print axioms Erdos601.Decisions.cut
#print axioms Erdos601.Decisions.decide
#print axioms Erdos601.Decisions.live_of_extension
#print axioms Erdos601.Decisions.absorbs
#print axioms Erdos601.Decisions.bounded
#print axioms Erdos601.Decisions.preservation_implies_distributivity
