import Erdos601Graph

/-! A finite power is witnessed recursively by an uncountable sequence
of separated witnesses of the preceding power. The application to
ordinal sums and the forcing interpretation are in the notes. -/
namespace Erdos601.CohenRows
open Set
variable {V I : Type*} [LinearOrder V] [LinearOrder I]

def Power (I : Type*) [LinearOrder I] : ℕ → Set V → Prop
  | 0, A => A.Nonempty
  | n+1, A => ∃ U : Set I, ¬U.Countable ∧ ∃ b : I → Set V,
      (∀ i ∈ U, b i ⊆ A ∧ Power I n (b i)) ∧
      ∀ i ∈ U, ∀ j ∈ U, i < j → ∀ x ∈ b i, ∀ y ∈ b j, x < y

theorem power_mono {A B : Set V} {n : ℕ} (h : A ⊆ B) (ha : Power I n A) :
    Power I n B := by
  cases n with
  | zero => exact Set.Nonempty.mono h ha
  | succ n =>
    obtain ⟨U,hu,b,hb,ord⟩ := ha
    exact ⟨U,hu,b,fun i hi ↦ ⟨(hb i hi).1.trans h,(hb i hi).2⟩,ord⟩

omit [LinearOrder I] in
theorem pick_common {P : Type*} [Countable P] {U : Set I} (hu : ¬U.Countable)
    (R : P → I → Prop) (ex : ∀ i ∈ U, ∃ p, R p i) :
    ∃ p, ¬ {i ∈ U | R p i}.Countable := by
  by_contra h
  apply hu
  have allp : ∀ p, {i ∈ U | R p i}.Countable := by
    intro p
    exact not_not.mp (fun hp ↦ h ⟨p,hp⟩)
  apply (countable_iUnion allp).mono
  intro i hi
  obtain ⟨p,hp⟩ := ex i hi
  exact mem_iUnion.mpr ⟨p,hi,hp⟩

theorem power_cover {P : Type*} [Countable P] (A : P → Set V)
    (n : ℕ) (B : Set V) (h : Power I n B) (cov : B ⊆ ⋃ p, A p) :
    ∃ p, Power I n (A p) := by
  induction n generalizing A B with
  | zero =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cov hx)
    exact ⟨p,x,hp⟩
  | succ n ih =>
    obtain ⟨U,hu,b,hb,ord⟩ := h
    obtain ⟨p,hp⟩ := pick_common hu (fun p i ↦ Power I n (b i ∩ A p)) (by
      intro i hi
      apply ih (fun i' ↦ b i ∩ A i') (b i) (hb i hi).2
      intro x hx
      obtain ⟨q,hq⟩ := mem_iUnion.mp (cov ((hb i hi).1 hx))
      exact mem_iUnion.mpr ⟨q,hx,hq⟩)
    refine ⟨p,_,hp,fun i ↦ b i ∩ A p,fun i hi ↦ ⟨inter_subset_right,hi.2⟩,?_⟩
    exact fun i hi j hj lt x hx y hy ↦ ord i hi.1 j hj.1 lt x hx.1 y hy.1

def Hit (cell : I → Set V) (n : ℕ) (A : Set V) : Prop :=
  ¬{i | Power I n (A ∩ cell i)}.Countable

theorem hit_cover {P : Type*} [Countable P] (cell : I → Set V) (n : ℕ)
    (A : P → Set V) (h : Hit cell n (⋃ p, A p)) : ∃ p, Hit cell n (A p) := by
  obtain ⟨p,hp⟩ := pick_common h (fun p i ↦ Power I n (A p ∩ cell i)) (by
    intro i hi
    apply power_cover (fun p ↦ A p ∩ cell i) n _ hi
    rintro x ⟨hx,hc⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨q,hq,hc⟩)
  exact ⟨p,fun hc ↦ hp (hc.mono fun _ hi ↦ hi.2)⟩

theorem robust_row {P : Type*} [Preorder P] [Countable P]
    (cell : I → Set V) (A : P → Set V) (p : P) :
    (∀ q ≤ p, ∀ n : ℕ, Hit cell (n+1) (⋃ r : Set.Iic q, A r.val)) ↔
      (∀ q ≤ p, ∀ n : ℕ, ∃ r ≤ q, Hit cell (n+1) (A r)) := by
  constructor
  · intro h q hq n
    obtain ⟨r,hr⟩ := hit_cover cell (n+1) (fun r : Set.Iic q ↦ A r.val) (h q hq n)
    exact ⟨r.val,r.property,hr⟩
  · intro h q hq n hc
    obtain ⟨r,hr,e⟩ := h q hq n
    apply e
    apply hc.mono
    intro i hi
    exact power_mono (fun x hx ↦ ⟨mem_iUnion.mpr ⟨⟨r,hr⟩,hx.1⟩,hx.2⟩) hi

/-- A fixed failure of the m-th cell demand survives countably many
unions. Varying the exponent is not allowed in this assertion. -/
theorem simultaneous_deficit {P : Type*} [Countable P] (cell : I → Set V)
    (n : ℕ) (A : P → Set V) (bad : ∀ p, ¬Hit cell n (A p)) :
    ¬Hit cell n (⋃ p, A p) := by
  intro h
  obtain ⟨p,hp⟩ := hit_cover cell n A h
  exact bad p hp

end Erdos601.CohenRows
#print axioms Erdos601.CohenRows.power_mono
#print axioms Erdos601.CohenRows.pick_common
#print axioms Erdos601.CohenRows.power_cover
#print axioms Erdos601.CohenRows.hit_cover
#print axioms Erdos601.CohenRows.robust_row
#print axioms Erdos601.CohenRows.simultaneous_deficit
