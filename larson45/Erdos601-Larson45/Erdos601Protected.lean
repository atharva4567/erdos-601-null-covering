import Erdos601Adaptive

/-! Simultaneous preservation, activation and independent row coordinates.
Forcing semantics and the diamond construction are in the accompanying notes. -/
namespace Erdos601.Protected
open Set Erdos601.Adaptive
universe u

section Steps
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

def residual (G : SimpleGraph V) (a b : Set V) : Set V :=
  (closed G a ∪ b)ᶜ

def keeps (G : SimpleGraph V) (a b : Set V) (Rs : Set (Set V)) : Prop :=
  ∀ R ∈ Rs, inheritedType (R ∩ residual G a b) = threshold

theorem delete_small {A E : Set V} (ha : inheritedType A = threshold)
    (he : inheritedType E < threshold) : inheritedType (A \ E) = threshold := by
  have h : (A \ E) ∪ (A ∩ E) = A := by ext; simp
  have hf : inheritedType ((A \ E) ∪ (A ∩ E)) = threshold := by rw [h,ha]
  exact (full_union _ _ hf).resolve_right
    ((lt_of_le_of_lt (Ordinal.type_mono inter_subset_right) he).ne)

theorem veto {G : SimpleGraph V} {a b : Set V} {Rs : Set (Set V)}
    (h : keeps G a b Rs) (C : Set V) (hc : C.Countable) :
    keeps G a (b ∪ C) Rs := by
  intro R hr
  let A := R ∩ residual G a b
  have eq : R ∩ residual G a (b ∪ C) = A \ C := by
    ext; simp only [A, residual, mem_inter_iff, mem_compl_iff, mem_union, mem_sdiff]; tauto
  rw [eq]
  have he : (A \ C) ∪ (A ∩ C) = A := by ext; simp
  exact (full_union _ _ (show inheritedType ((A \ C) ∪ (A ∩ C)) = threshold by
    rw [he]; exact h R hr)).resolve_right (small_ne (hc.mono inter_subset_right))

/-- Simultaneous preservation for an entire batch, including the grid
case whenever its total closed neighborhood is small. -/
theorem batch {G : SimpleGraph V} {a b : Set V} {Rs : Set (Set V)}
    (h : keeps G a b Rs) (S : Set V) (loss : inheritedType (closed G S) < threshold) :
    keeps G (a ∪ S) b Rs := by
  intro R hr
  have eq : closed G (a ∪ S) = closed G a ∪ closed G S := by
    ext z
    constructor
    · rintro ⟨x,hx | hx,hz⟩
      · exact Or.inl ⟨x,hx,hz⟩
      · exact Or.inr ⟨x,hx,hz⟩
    · rintro (⟨x,hx,hz⟩ | ⟨x,hx,hz⟩)
      · exact ⟨x, Or.inl hx,hz⟩
      · exact ⟨x, Or.inr hx,hz⟩
  have e : R ∩ residual G (a ∪ S) b = (R ∩ residual G a b) \ closed G S := by
    ext; simp only [residual, eq, mem_inter_iff, mem_compl_iff, mem_union, mem_sdiff]; tauto
  rw [e]
  exact delete_small (h R hr) loss

theorem single {G : SimpleGraph V} {a b : Set V} {Rs : Set (Set V)}
    (h : keeps G a b Rs) (hi : GraphIndependent G a) (hd : Disjoint a b)
    (x : V) (hx : x ∈ residual G a b) (loss : inheritedType (closed G {x}) < threshold) :
    keeps G (insert x a) b Rs ∧ GraphIndependent G (insert x a) ∧ Disjoint (insert x a) b := by
  have hn : x ∉ closed G a ∪ b := hx
  refine ⟨?_, ?_, ?_⟩
  · simpa only [union_singleton] using batch h {x} loss
  · rintro v w (rfl | hv) (rfl | hw) e
    · exact e.ne rfl
    · exact hn (Or.inl ⟨w,hw,Or.inr e.symm⟩)
    · exact hn (Or.inl ⟨v,hv,Or.inr e⟩)
    · exact hi hv hw e
  · apply disjoint_left.mpr
    rintro v (rfl | hv) hb
    · exact hn (Or.inr hb)
    · exact disjoint_left.mp hd hv hb

end Steps

/-- A common finite veto for uncountably many finite child vetoes.
Countably many later selections still leave uncountably many usable children. -/
theorem child_veto {I V : Type*} (U : Set I) (hu : ¬U.Countable)
    (a : Set V) (f : I → Finset V) (ok : ∀ i ∈ U, Disjoint (f i : Set V) a) :
    ∃ F : Finset V, Disjoint (F : Set V) a ∧ ∀ W : Set V, W.Countable →
      Disjoint (F : Set V) W → ¬{i ∈ U | Disjoint (f i : Set V) W}.Countable := by
  classical
  let B : Set (I ⊕ V) := Sum.inl '' U
  have big : ¬B.Countable := by
    intro h
    apply hu
    apply (h.preimage (show Function.Injective (Sum.inl : I → I ⊕ V) from Sum.inl_injective)).mono
    exact fun i hi ↦ ⟨i,hi,rfl⟩
  let s : I ⊕ V → Finset (I ⊕ V) := Sum.elim (fun i ↦ (f i).image Sum.inr) (fun _ ↦ ∅)
  obtain ⟨P,sub,large,F,hF⟩ := clean_pool B big s
  let K := (F.toRight).filter (· ∉ a)
  refine ⟨K, disjoint_left.mpr (fun v hv ha ↦ (Finset.mem_filter.mp hv).2 ha), ?_⟩
  intro W hw hd hc
  have fiber (v : V) (hv : v ∈ W) : {x ∈ P | Sum.inr v ∈ s x}.Countable := by
    by_cases ha : v ∈ a
    · apply countable_empty.mono
      rintro x ⟨hx,hm⟩
      obtain ⟨i,hi,rfl⟩ := sub hx
      have hmem : v ∈ f i := by simpa [s] using hm
      exact (disjoint_left.mp (ok i hi) hmem ha).elim
    apply hF
    intro h
    exact disjoint_left.mp hd (Finset.mem_filter.mpr ⟨by simpa using h,ha⟩) hv
  apply large
  apply ((hc.image (Sum.inl : I → I ⊕ V)).union (hw.biUnion fiber)).mono
  intro x hx
  obtain ⟨i,hi,rfl⟩ := sub hx
  by_cases h : Disjoint (f i : Set V) W
  · exact Or.inl ⟨i,⟨hi,h⟩,rfl⟩
  obtain ⟨v,hv,hW⟩ := not_disjoint_iff.mp h
  exact Or.inr (mem_iUnion₂.mpr ⟨v,hW,hx,by simpa [s] using hv⟩)

section Rows
variable {I J : Type*} (r : I → J → Bool)

/-- A partial row code is thin if prescribing infinitely many coordinates
can hold of only countably many rows. -/
def thinCodes : Prop :=
  ∀ K : Set J, K.Infinite → ∀ b : J → Bool, {i | ∀ j ∈ K, r i j = b j}.Countable

def polarized (U : Set I) : Set J :=
  {j | ∃ b, {i ∈ U | r i j ≠ b}.Countable}

theorem finite_polarized (thin : thinCodes r) (U : Set I) (many : ¬U.Countable) :
    (polarized r U).Finite := by
  classical
  by_contra hinf
  obtain ⟨K,ks,kc,ki⟩ := Set.Infinite.exists_subset_countable_infinite
    (show (polarized r U).Infinite from hinf)
  have ex : ∀ j : J, ∃ b, j ∈ K → {i ∈ U | r i j ≠ b}.Countable := by
    intro j
    by_cases hj : j ∈ K
    · obtain ⟨b,hb⟩ := ks hj
      exact ⟨b,fun _ ↦ hb⟩
    · exact ⟨false,fun h ↦ (hj h).elim⟩
  choose b hb using ex
  apply many
  apply ((thin K ki b).union (kc.biUnion hb)).mono
  intro i hi
  by_cases h : ∀ j ∈ K, r i j = b j
  · exact Or.inl h
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hi,hne⟩)

theorem fresh_coordinate [Uncountable J] {L : Type*} [Countable L] (thin : thinCodes r)
    (U : L → Set I) (many : ∀ l, ¬(U l).Countable) (old : Set J) (small : old.Countable) :
    ∃ j ∉ old, ∀ l b, ¬ {i ∈ U l | r i j = b}.Countable := by
  classical
  have hc := small.union (countable_iUnion (fun l ↦
    (finite_polarized r thin _ (many l)).countable))
  obtain ⟨j,_,hj⟩ := Set.not_subset.mp (fun h ↦ not_countable_univ (hc.mono h))
  refine ⟨j,fun h ↦ hj (Or.inl h), ?_⟩
  intro l b hb
  apply hj
  right
  refine mem_iUnion.mpr ⟨l,!b,?_⟩
  apply hb.mono
  rintro i ⟨hi,h⟩
  refine ⟨hi,?_⟩
  cases b <;> cases he : r i j <;> simp_all

end Rows

/-- The deciding condition need not contain any of the later reservoir lists.
Only cross-disjointness of the two vertex coordinates is used. -/
theorem decision_obstruction {P V : Type*} (a b : P → Set V) (μ : P → ℕ)
    (mono : ∀ p q, a p ⊆ a q → b p ⊆ b q → μ p ≤ μ q)
    (F : Set P) (compat : ∀ p ∈ F, ∀ q ∈ F, Disjoint (a p) (b q))
    (s : ℕ → P) (hs : ∀ n, s n ∈ F) (high : ∀ n, n ≤ μ (s n))
    (C : Set V) (bound : ∀ n, a (s n) ∪ b (s n) ⊆ C)
    (q : P) (hq : q ∈ F) (dec : C ⊆ a q ∪ b q) : False := by
  have step (n : ℕ) : n ≤ μ q := by
    refine (high n).trans (mono _ _ ?_ ?_)
    · intro x hx
      exact (dec (bound n (Or.inl hx))).resolve_right
        (fun h ↦ disjoint_left.mp (compat _ (hs n) _ hq) hx h)
    · intro x hx
      exact (dec (bound n (Or.inr hx))).resolve_left
        (fun h ↦ disjoint_left.mp (compat _ hq _ (hs n)) h hx)
  exact (Nat.lt_succ_self (μ q)).not_ge (step (μ q + 1))

end Erdos601.Protected

#print axioms Erdos601.Protected.delete_small
#print axioms Erdos601.Protected.veto
#print axioms Erdos601.Protected.batch
#print axioms Erdos601.Protected.single
#print axioms Erdos601.Protected.child_veto
#print axioms Erdos601.Protected.finite_polarized
#print axioms Erdos601.Protected.fresh_coordinate
#print axioms Erdos601.Protected.decision_obstruction
