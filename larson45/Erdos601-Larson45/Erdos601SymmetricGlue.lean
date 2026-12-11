import Mathlib.Data.Set.Basic

/- Finite packets can be represented by their sets of atoms. A chart is
   a model on the common height, with its map into the reference model. -/
namespace Erdos601.SymmetricGlue

variable {A J : Type*} (inside : J → Set A) (pull : J → A → A)
  (old localPart : Set A)

def glued : Set A :=
  old ∪ {x | ∃ j, x ∈ inside j ∧ pull j x ∈ localPart}

theorem exact_section
    (trace : ∀ j x, x ∈ inside j → x ∈ old → pull j x ∈ localPart)
    (overlap : ∀ i j x, x ∈ inside i → x ∈ inside j → pull i x = pull j x)
    (i : J) {x : A} (hx : x ∈ inside i) :
    x ∈ glued inside pull old localPart ↔ pull i x ∈ localPart := by
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact trace i x hx h
    · rwa [overlap i j x hx hj]
  · exact fun h => Or.inr ⟨i, hx, h⟩

theorem no_conflict (bad : A → A → Prop)
    (trace : ∀ j x, x ∈ inside j → x ∈ old → pull j x ∈ localPart)
    (overlap : ∀ i j x, x ∈ inside i → x ∈ inside j → pull i x = pull j x)
    (sameKey : ∀ j x y, bad x y → (x ∈ inside j ↔ y ∈ inside j))
    (transport : ∀ j x y, x ∈ inside j → y ∈ inside j →
      bad x y → bad (pull j x) (pull j y))
    (left : ∀ x ∈ old, ∀ y ∈ old, ¬ bad x y)
    (right : ∀ x ∈ localPart, ∀ y ∈ localPart, ¬ bad x y)
    {x y : A} (hx : x ∈ glued inside pull old localPart)
    (hy : y ∈ glued inside pull old localPart) : ¬ bad x y := by
  intro h
  have impossible (j : J) (hi : x ∈ inside j) : False := by
    have hj := (sameKey j x y h).mp hi
    exact right _ ((exact_section inside pull old localPart trace overlap j hi).mp hx)
      _ ((exact_section inside pull old localPart trace overlap j hj).mp hy)
      (transport j x y hi hj h)
  rcases hx with hx | ⟨j, hj, _⟩
  · rcases hy with hy | ⟨j, hj, _⟩
    · exact left x hx y hy h
    · exact impossible j ((sameKey j x y h).mpr hj)
  · exact impossible j hj

inductive Path (step : A → A → Prop) : A → A → Prop
  | nil (x) : Path step x x
  | next {x y z} : Path step x y → step y z → Path step x z

theorem closed_paths (step : A → A → Prop)
    (trace : ∀ j x, x ∈ inside j → x ∈ old → pull j x ∈ localPart)
    (overlap : ∀ i j x, x ∈ inside i → x ∈ inside j → pull i x = pull j x)
    (external : ∀ x y, step x y → x ∈ old → y ∈ glued inside pull old localPart)
    (liftStep : ∀ i x y, step x y → x ∈ inside i →
      ∃ j, y ∈ inside j ∧ (pull i x ∈ localPart → pull j y ∈ localPart))
    {x y : A} (hx : x ∈ glued inside pull old localPart)
    (h : Path step x y) : y ∈ glued inside pull old localPart := by
  induction h with
  | nil => exact hx
  | next _ hs ih =>
    rcases ih with ho | ⟨i, hi, ht⟩
    · exact external _ _ hs ho
    · obtain ⟨j, hj, hjt⟩ := liftStep i _ _ hs hi
      exact (exact_section inside pull old localPart trace overlap j hj).mpr (hjt ht)

#print axioms exact_section
#print axioms no_conflict
#print axioms closed_paths
end Erdos601.SymmetricGlue
