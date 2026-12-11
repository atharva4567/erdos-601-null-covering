import Erdos601TreeKernel
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Fixed intervals can impose arbitrary forbidden pairs using a forest of stars.
The ordinal arrangement of slots and the forcing arguments are external. -/
namespace Erdos601.Reservations
open Set

variable {R L : Type*}

/-- A leaf has just one neighbor, its designated root. -/
def stars (p : L → R) : SimpleGraph (R ⊕ L) where
  Adj x y := (∃ l, x = .inl (p l) ∧ y = .inr l) ∨
             (∃ l, y = .inl (p l) ∧ x = .inr l)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by
    rintro x (⟨l, rfl, h⟩ | ⟨l, rfl, h⟩) <;> cases h⟩

theorem stars_rayless (p : L → R) : Rayless (stars p) := by
  rintro ⟨f, inj, edge⟩
  have root (n : ℕ) (l : L) (h : f (n+1) = .inr l) : False := by
    have adj : ∀ x, (stars p).Adj x (.inr l) → x = .inl (p l) := by
      rintro x (⟨m, hx, he⟩ | ⟨m, he, _⟩)
      · cases he
        exact hx
      · cases he
    have e := edge n
    have e' := (edge (n+1)).symm
    rw [h] at e e'
    have bad := inj ((adj _ e).trans (adj _ e').symm)
    omega
  rcases edge 1 with ⟨l, _, h⟩ | ⟨l, _, h⟩
  · exact root 1 l h
  · exact root 0 l h

variable {I X : Type*}

/-- Each forbidden pair has its own interval of leaves. Each half has
one copy for every index in X. -/
abbrev Test (bad : (I × X) → (I × X) → Prop) :=
  {q : (I × X) × (I × X) // bad q.1 q.2}

def parent (bad : (I × X) → (I × X) → Prop)
    (l : Test bad × Bool × X) : I × X :=
  if l.2.1 then l.1.val.1 else l.1.val.2

def picked (bad : (I × X) → (I × X) → Prop) (f : I → X)
    (g : Test bad → Bool × X) : Set ((I × X) ⊕ (Test bad × Bool × X)) :=
  range (fun i ↦ Sum.inl (i, f i)) ∪ range (fun q ↦ Sum.inr (q, g q))

theorem transversal_iff [Nonempty X] (bad : (I × X) → (I × X) → Prop) (f : I → X) :
    (∃ g, GraphIndependent (stars (parent bad)) (picked bad f g)) ↔
      ∀ i j, ¬bad (i, f i) (j, f j) := by
  classical
  constructor
  · rintro ⟨g, hi⟩ i j h
    let q : Test bad := ⟨((i, f i), (j, f j)), h⟩
    have hl : Sum.inr (q, g q) ∈ picked bad f g := Or.inr ⟨q, rfl⟩
    have hr : Sum.inl (parent bad (q, g q)) ∈ picked bad f g := by
      left
      cases e : (g q).1
      · exact ⟨j, by simp [parent, e, q]⟩
      · exact ⟨i, by simp [parent, e, q]⟩
    exact hi hr hl (Or.inl ⟨_, rfl, rfl⟩)
  · intro hf
    let g : Test bad → Bool × X := fun q ↦
      (decide (f q.val.1.1 ≠ q.val.1.2), Classical.arbitrary X)
    have avoid (q : Test bad) (i : I) : (i, f i) ≠ parent bad (q, g q) := by
      rcases q with ⟨⟨⟨a, x⟩, ⟨b, y⟩⟩, h⟩
      by_cases ha : f a = x
      · subst x
        simp only [parent, g, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        rintro he
        cases he
        exact hf a i h
      · simp only [parent, g, ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        intro he
        cases he
        exact ha rfl
    have no (l : Test bad × Bool × X) (hr : Sum.inl (parent bad l) ∈ picked bad f g)
        (hl : Sum.inr l ∈ picked bad f g) : False := by
      rcases hl with ⟨_, h⟩ | ⟨q, h⟩
      · cases h
      cases h
      rcases hr with ⟨i, hi⟩ | ⟨_, hi⟩
      · exact avoid q i (Sum.inl.inj hi)
      · cases hi
    refine ⟨g, ?_⟩
    rintro x y hx hy (⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩)
    · exact no l hx hy
    · exact no l hy hx

/-- A forbidden-pair test using the color of a special tree already
precludes an independent transversal, with arbitrary multiplicities. -/
theorem color_obstruction [Uncountable I] [Nonempty X] (color : I → X → ℕ)
    (bad : (I × X) → (I × X) → Prop)
    (conflict : ∀ i j x y, i ≠ j → color i x = color j y → bad (i,x) (j,y))
    (f : I → X) (g : Test bad → Bool × X) :
    ¬ GraphIndependent (stars (parent bad)) (picked bad f g) := by
  intro hi
  have free := (transversal_iff bad f).mp ⟨g, hi⟩
  have inj : Function.Injective (fun i ↦ color i (f i)) := by
    intro i j he
    by_contra h
    exact free i j (conflict i j _ _ h he)
  exact not_countable (Function.Injective.countable inj)

/-- Even if the ranges are larger than transversals, every two chosen
roots avoid all forbidden pairs whose test interval the range meets. -/
theorem hit_test {bad : (I × X) → (I × X) → Prop}
    {S : Set ((I × X) ⊕ (Test bad × Bool × X))}
    (hi : GraphIndependent (stars (parent bad)) S)
    (q : Test bad) (hit : ∃ a, Sum.inr (q,a) ∈ S)
    (left : Sum.inl q.val.1 ∈ S) (right : Sum.inl q.val.2 ∈ S) : False := by
  obtain ⟨a, ha⟩ := hit
  have hr : Sum.inl (parent bad (q,a)) ∈ S := by
    cases h : a.1
    · simpa only [parent, h, Bool.false_eq_true, ↓reduceIte] using right
    · simpa only [parent, h, ↓reduceIte] using left
  exact hi hr ha (Or.inl ⟨_, rfl, rfl⟩)

/-- For a set of already chosen roots with no forbidden pair, a whole
half of each test interval can be used. No restriction on multiplicities. -/
theorem full_halves (bad : (I × X) → (I × X) → Prop) (B : Set (I × X))
    (free : ∀ x ∈ B, ∀ y ∈ B, ¬ bad x y) :
    ∃ side : Test bad → Bool, GraphIndependent (stars (parent bad))
      ((Sum.inl '' B) ∪ {v | ∃ q z, v = Sum.inr (q, side q, z)}) := by
  classical
  let side : Test bad → Bool := fun q ↦ decide (q.val.1 ∉ B)
  have safe (q : Test bad) (z : X) : parent bad (q, side q, z) ∉ B := by
    by_cases h : q.val.1 ∈ B
    · simpa [parent, side, h] using (fun k ↦ free _ h _ k q.property : q.val.2 ∉ B)
    · simp [parent, side, h]
  let S : Set ((I × X) ⊕ (Test bad × Bool × X)) :=
    (Sum.inl '' B) ∪ {v | ∃ q z, v = Sum.inr (q, side q, z)}
  have no (l : Test bad × Bool × X) (hr : Sum.inl (parent bad l) ∈ S)
      (hl : Sum.inr l ∈ S) : False := by
    rcases hl with ⟨_, _, h⟩ | ⟨q,z,h⟩
    · cases h
    cases h
    rcases hr with ⟨x, hx, he⟩ | ⟨_, _, he⟩
    · exact safe q z (Sum.inl.inj he ▸ hx)
    · cases he
  refine ⟨side, ?_⟩
  rintro x y hx hy (⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩)
  · exact no l hx hy
  · exact no l hy hx

/-- Each countable set of indices used inside a regular block has an
unused strict upper bound if the block has uncountable cofinality. -/
theorem countable_headroom {B : Type*} [LinearOrder B]
    (bound : ∀ S : Set B, S.Countable → ∃ b, ∀ x ∈ S, x < b)
    (used : ℕ → Set B) (hc : ∀ n, (used n).Countable) :
    ∃ b, ∀ n, ∀ x ∈ used n, x < b := by
  obtain ⟨b, hb⟩ := bound _ (countable_iUnion hc)
  exact ⟨b, fun n x hx ↦ hb x (mem_iUnion.mpr ⟨n, hx⟩)⟩

/-- Pasting fixed isolated assignments into disjoint ordered slots.
The unchanged part uses an independent map, and order between the two
parts is supplied by the separating bounds. -/
theorem paste_isolated {D V : Type*} [LinearOrder D] [LinearOrder V]
    (G : SimpleGraph V) (A B : Set D) (f g : D → V)
    (hf : StrictMonoOn f (A \ B)) (hg : StrictMonoOn g (A ∩ B))
    (hi : GraphIndependent G (f '' (A \ B)))
    (iso : ∀ x ∈ A ∩ B, ∀ v, ¬G.Adj (g x) v)
    (sep : ∀ x ∈ A \ B, ∀ y ∈ A ∩ B,
      (x < y → f x < g y) ∧ (y < x → g y < f x)) :
    ∃ h, EqOn h f (A \ B) ∧ EqOn h g (A ∩ B) ∧
      StrictMonoOn h A ∧ GraphIndependent G (h '' A) := by
  classical
  let h := fun x ↦ if x ∈ B then g x else f x
  have hf' : EqOn h f (A \ B) := fun _ hx ↦ if_neg hx.2
  have hg' : EqOn h g (A ∩ B) := fun _ hx ↦ if_pos hx.2
  refine ⟨h, hf', hg', ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases bx : x ∈ B <;> by_cases by' : y ∈ B <;> simp only [h, bx, by', ↓reduceIte]
    · exact hg ⟨hx,bx⟩ ⟨hy,by'⟩ hxy
    · exact (sep y ⟨hy,by'⟩ x ⟨hx,bx⟩).2 hxy
    · exact (sep x ⟨hx,bx⟩ y ⟨hy,by'⟩).1 hxy
    · exact hf ⟨hx,bx⟩ ⟨hy,by'⟩ hxy
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ he
    by_cases bx : x ∈ B
    · rw [hg' ⟨hx,bx⟩] at he
      exact iso x ⟨hx,bx⟩ _ he
    by_cases by' : y ∈ B
    · rw [hg' ⟨hy,by'⟩] at he
      exact iso y ⟨hy,by'⟩ _ he.symm
    exact hi ⟨x, ⟨hx,bx⟩, (hf' ⟨hx,bx⟩).symm⟩
      ⟨y, ⟨hy,by'⟩, (hf' ⟨hy,by'⟩).symm⟩ he

section Spacing
open Ordinal

/-- A partial ordinal embedding extendible to each intermediate argument
cannot compress the interval, even if that interval is uncountable. -/
theorem gap_preserved {J : Type*} (A : J → Set Ordinal) (K : J → Set (Ordinal → Ordinal))
    (inc : ∀ i t, t ∈ K i → StrictMonoOn t (A i))
    (extend : ∀ i t, t ∈ K i → ∀ x ∈ A i, ∀ y < x,
      ∃ j u, u ∈ K j ∧ A i ⊆ A j ∧ EqOn u t (A i) ∧ y ∈ A j)
    (a b : Ordinal) : ∀ i t, t ∈ K i → a ∈ A i → a + b ∈ A i →
      t a + b ≤ t (a+b) := by
  have wf : WellFounded ((· < ·) : Ordinal → Ordinal → Prop) := wellFounded_lt
  induction b using wf.induction with
  | h b ih =>
    intro i t ht ha hb
    by_cases hz : b = 0
    · simp [hz]
    by_contra! hlt
    obtain ⟨d, hd, hle⟩ := (Ordinal.lt_add_iff hz).mp hlt
    have h : a+d < a+b := add_lt_add_right hd _
    obtain ⟨j,u,hu,sub,he,hmem⟩ := extend i t ht _ hb _ h
    have ho := (ih d hd j u hu (sub ha) hmem).trans_lt (inc j u hu hmem (sub hb) h)
    rw [he ha, he hb] at ho
    exact ho.not_ge hle

/-- A hidden lower point and a visible point more than κ positions later
give a strict common ceiling for all earlier visible arguments. -/
theorem reserved_ceiling {J : Type*} (A : J → Set Ordinal) (K : J → Set (Ordinal → Ordinal))
    (inc : ∀ i t, t ∈ K i → StrictMonoOn t (A i))
    (extend : ∀ i t, t ∈ K i → ∀ x ∈ A i, ∀ y < x,
      ∃ j u, u ∈ K j ∧ A i ⊆ A j ∧ EqOn u t (A i) ∧ y ∈ A j)
    (i : J) (t : Ordinal → Ordinal) (ht : t ∈ K i)
    (a κ w : Ordinal) (ha : a ∈ A i) (hw : w ∈ A i) (h : a + κ < w) :
    t a + κ < t w ∧ ∀ j u, u ∈ K j → A i ⊆ A j → EqOn u t (A i) →
      ∀ x ∈ A j, x < a → u x < t a := by
  constructor
  · obtain ⟨j,u,hu,sub,he,hm⟩ := extend i t ht _ hw _ h
    have ho := (gap_preserved A K inc extend a κ j u hu (sub ha) hm).trans_lt
      (inc j u hu hm (sub hw) h)
    rwa [he ha, he hw] at ho
  · intro j u hu sub he x hx hxa
    rw [← he ha]
    exact inc j u hu hx (sub ha) hxa

end Spacing
end Erdos601.Reservations

#print axioms Erdos601.Reservations.stars_rayless
#print axioms Erdos601.Reservations.transversal_iff
#print axioms Erdos601.Reservations.color_obstruction
#print axioms Erdos601.Reservations.hit_test
#print axioms Erdos601.Reservations.full_halves
#print axioms Erdos601.Reservations.countable_headroom
#print axioms Erdos601.Reservations.paste_isolated
#print axioms Erdos601.Reservations.gap_preserved
#print axioms Erdos601.Reservations.reserved_ceiling
