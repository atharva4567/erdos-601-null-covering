import Erdos601Graph
import Mathlib.Data.Set.Finite.Basic

/- The star forest that obstructs growth in every touched column. -/
namespace Erdos601.TouchedColumn

open Set

variable {Col : Type*} [Zero Col]

def parentEdge (parent : Col → ℕ → ℕ) (root leaf : Col × ℕ) : Prop :=
  root.1 = 0 ∧ leaf.1 ≠ 0 ∧ root.2 = parent leaf.1 leaf.2

def stars (parent : Col → ℕ → ℕ) : SimpleGraph (Col × ℕ) where
  Adj x y := parentEdge parent x y ∨ parentEdge parent y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.2.1 e.1) (fun e => e.2.1 e.1)⟩

def slice (A : Set (Col × ℕ)) (i : Col) : Set ℕ := {n | (i, n) ∈ A}

theorem leaf_unique {parent : Col → ℕ → ℕ} {x u v : Col × ℕ} (hx : x.1 ≠ 0)
    (hu : (stars parent).Adj x u) (hv : (stars parent).Adj x v) : u = v := by
  obtain hu | hu := hu
  · exact (hx hu.1).elim
  obtain hv | hv := hv
  · exact (hx hv.1).elim
  exact Prod.ext (hu.1.trans hv.1.symm) (hu.2.2.trans hv.2.2.symm)

theorem stars_rayless (parent : Col → ℕ → ℕ) : Rayless (stars parent) := by
  rintro ⟨f, injective, step⟩
  by_cases root : (f 1).1 = 0
  · have next : (f 2).1 ≠ 0 := by
      obtain edge | edge := step 1
      · exact edge.2.1
      · exact (edge.2.1 root).elim
    exact (by decide : (1 : ℕ) ≠ 3)
      (injective (leaf_unique next (step 1).symm (step 2)))
  · exact (by decide : (0 : ℕ) ≠ 2)
      (injective (leaf_unique root (step 0).symm (step 1)))

theorem one_contact {parent : Col → ℕ → ℕ}
    (unique : ∀ i ≠ 0, Function.Injective (parent i))
    {x : Col × ℕ} {i : Col} {n m : ℕ}
    (hn : (stars parent).Adj x (i,n)) (hm : (stars parent).Adj x (i,m)) : n = m := by
  by_cases hi : i = 0
  · have hx : x.1 ≠ 0 := by
      obtain e | e := hn
      · exact (e.2.1 hi).elim
      · exact e.2.1
    exact congrArg Prod.snd (leaf_unique hx hn hm)
  · have pn : parentEdge parent x (i,n) := hn.resolve_right fun e => hi e.1
    have pm : parentEdge parent x (i,m) := hm.resolve_right fun e => hi e.1
    exact unique i hi (pn.2.2.symm.trans pm.2.2)

theorem omitted_class {J : Type*} {parent : Col → ℕ → ℕ} (tag : Col → J)
    (listed : J → Set ℕ)
    (covers : ∀ S : Set ℕ, S.Infinite → 0 ∉ S → ∃ j, listed j = S)
    (parents : ∀ i ≠ 0, ∀ n ≠ 0, parent i n ∈ listed (tag i))
    {A : Set (Col × ℕ)} (independent : GraphIndependent (stars parent) A)
    (many : (slice A 0).Infinite) (omitZero : 0 ∉ slice A 0) :
    ∃ j, ∀ i ≠ 0, tag i = j → slice A i ⊆ {0} := by
  obtain ⟨j, hj⟩ := covers (slice A 0) many omitZero
  refine ⟨j, ?_⟩
  intro i hi ht n hn
  by_cases h : n = 0
  · exact h
  · have hroot : parent i n ∈ slice A 0 := by
      simpa only [ht, hj] using parents i hi n h
    exact (independent hroot hn (Or.inl ⟨rfl, hi, rfl⟩)).elim

theorem no_hits_in_all_classes {J : Type*} {parent : Col → ℕ → ℕ} (tag : Col → J)
    (listed : J → Set ℕ)
    (covers : ∀ S : Set ℕ, S.Infinite → 0 ∉ S → ∃ j, listed j = S)
    (parents : ∀ i ≠ 0, ∀ n ≠ 0, parent i n ∈ listed (tag i))
    {A : Set (Col × ℕ)} (independent : GraphIndependent (stars parent) A)
    (many : (slice A 0).Infinite) (omitZero : 0 ∉ slice A 0) :
    ¬ ∀ j, ∃ i ≠ 0, tag i = j ∧ (slice A i).Infinite := by
  intro hits
  obtain ⟨j, omitted⟩ := omitted_class tag listed covers parents independent many omitZero
  obtain ⟨i, hi, ht, inf⟩ := hits j
  exact inf ((finite_singleton 0).subset (omitted i hi ht))

#print axioms stars_rayless
#print axioms one_contact
#print axioms omitted_class
#print axioms no_hits_in_all_classes
end Erdos601.TouchedColumn
