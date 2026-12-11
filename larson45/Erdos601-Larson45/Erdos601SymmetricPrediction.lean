import Mathlib.Data.Set.Countable

/- Lists obtained from the generic union of finite packets. A name is
   evaluated by positive witnesses alone, restricted to one model. -/
namespace Erdos601.SymmetricPrediction

open Set

variable {Cut Model Name Packet : Type*} [LinearOrder Cut]

def read (δ : Cut) (inside : Set Packet) (yes : Name → Cut → Set Packet)
    (occurs : Set Packet) (a : Name) : Set Cut :=
  {i | i < δ ∧ ∃ p ∈ inside, p ∈ yes a i ∧ p ∈ occurs}

theorem transport {δ : Cut} {left right seen : Set Packet}
    {yes : Name → Cut → Set Packet} {a b : Name} (f : Packet → Packet)
    (onto : MapsTo f left right) (surj : SurjOn f left right)
    (entry : ∀ i < δ, ∀ p ∈ left, p ∈ yes a i ↔ f p ∈ yes b i)
    (mirror : ∀ p ∈ left, p ∈ seen ↔ f p ∈ seen) :
    read δ left yes seen a = read δ right yes seen b := by
  ext i
  constructor
  · rintro ⟨hi, p, hp, he, hs⟩
    exact ⟨hi, f p, onto hp, (entry i hi p hp).mp he, (mirror p hp).mp hs⟩
  · rintro ⟨hi, q, hq, he, hs⟩
    obtain ⟨p, hp, rfl⟩ := surj hq
    exact ⟨hi, p, hp, (entry i hi p hp).mpr he, (mirror p hp).mpr hs⟩

theorem lists (active : Cut → Set Model) (names : Model → Set Name)
    (packets : Model → Set Packet) (yes : Name → Cut → Set Packet)
    (seen : Set Packet)
    (small : ∀ M, (names M).Countable)
    (twins : ∀ δ M, M ∈ active δ → ∀ N ∈ active δ, ∀ a ∈ names M,
      ∃ b ∈ names N, ∃ f : Packet → Packet,
        MapsTo f (packets M) (packets N) ∧ SurjOn f (packets M) (packets N) ∧
        (∀ i < δ, ∀ p ∈ packets M, p ∈ yes a i ↔ f p ∈ yes b i) ∧
        (∀ p ∈ packets M, p ∈ seen ↔ f p ∈ seen))
    (capture : ∀ X : Set Cut, ∃ δ, ∃ M ∈ active δ, ∃ a ∈ names M,
      ∀ i < δ, i ∈ X ↔ ∃ p ∈ packets M, p ∈ yes a i ∧ p ∈ seen) :
    ∃ L : Cut → Set (Set Cut), (∀ δ, (L δ).Countable) ∧
      ∀ X : Set Cut, ∃ δ, X ∩ Iio δ ∈ L δ := by
  let L := fun δ => {s | ∃ M ∈ active δ, ∃ a ∈ names M,
    s = read δ (packets M) yes seen a}
  refine ⟨L, ?_, ?_⟩
  · intro δ
    by_cases h : (active δ).Nonempty
    · obtain ⟨N, hN⟩ := h
      apply ((small N).image (read δ (packets N) yes seen)).mono
      rintro s ⟨M, hM, a, ha, rfl⟩
      obtain ⟨b, hb, f, hf, hs, he, hm⟩ := twins δ M hM N hN a ha
      exact ⟨b, hb, (transport f hf hs he hm).symm⟩
    · apply Set.countable_empty.mono
      rintro s ⟨M, hM, _⟩
      exact (h ⟨M, hM⟩).elim
  · intro X
    obtain ⟨δ, M, hM, a, ha, h⟩ := capture X
    refine ⟨δ, M, hM, a, ha, ?_⟩
    ext i
    exact ⟨fun ⟨hx, hi⟩ => ⟨hi, (h i hi).mp hx⟩,
      fun ⟨hi, hw⟩ => ⟨(h i hi).mpr hw, hi⟩⟩

#print axioms transport
#print axioms lists
end Erdos601.SymmetricPrediction
