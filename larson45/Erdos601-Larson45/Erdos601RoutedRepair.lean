import Erdos601SuslinAudit

namespace Erdos601.RoutedRepair

open Erdos601.SuslinAudit

universe u

variable {V T D : Type*}

def RoutedEligible (ht : T → Ordinal.{u}) (bit : T → Ordinal.{u} → D)
    (tag : V → T) (label : V → Finset Ordinal.{u})
    (active : Ordinal.{u} → ℕ → Prop) (route : Ordinal.{u} → ℕ → T)
    (x : V) (b : Ordinal.{u}) (n : ℕ) : Prop :=
  active b n ∧ b ∈ label x ∧ b ≤ ht (tag x) ∧ Ext ht bit (tag x) (route b n)

/-- A parent uses the menu assigned to its tag at the greatest eligible marker.
It preserves both the eligibility and the route index at every smaller eligible marker. -/
theorem routed_parent_exists (ht : T → Ordinal.{u}) (bit : T → Ordinal.{u} → D)
    (tag : V → T) (label : V → Finset Ordinal.{u})
    (active : Ordinal.{u} → ℕ → Prop) (route : Ordinal.{u} → ℕ → T)
    (menu : Ordinal.{u} → ℕ → Set V)
    (unique : ∀ b t n m, Ext ht bit t (route b n) → Ext ht bit t (route b m) → n = m)
    (lim : ∀ b n, active b n → Order.IsSuccLimit b)
    (old : ∀ b n, active b n → ht (route b n) < b)
    (cut : ∀ b n, active b n → ∀ y ∈ menu b n, ht (tag y) < b ∧ ∀ i ∈ label y, i < b)
    (split : ∀ t h, h < ht t → ∃ v, ht v = Order.succ h ∧
      (∀ i < h, bit v i = bit t i) ∧ bit v h ≠ bit t h)
    (productive : ∀ b n, active b n → ∀ v, Ext ht bit v (route b n) → ht v < b →
      ∀ q : Finset Ordinal.{u}, (∀ i ∈ q, i < b) → ∀ k : ℕ, ∃ y ∈ menu b n,
        Ext ht bit (tag y) v ∧ q ⊆ label y ∧ k < (label y).card)
    (x : V) (g : Ordinal.{u}) (n : ℕ)
    (atMarker : RoutedEligible ht bit tag label active route x g n)
    (largest : ∀ b m, RoutedEligible ht bit tag label active route x b m → b ≤ g) :
    ∃ y ∈ menu g n, ht (tag y) < g ∧ (∀ i ∈ label y, i < g) ∧
      (∀ i ∈ label x, i < g → i ∈ label y) ∧ (label x).card < (label y).card ∧
      (∃ i < g, i < ht (tag y) ∧ bit (tag x) i ≠ bit (tag y) i) ∧
      ∀ b m, RoutedEligible ht bit tag label active route x b m → b ≠ g →
        RoutedEligible ht bit tag label active route y b m ∧ b < ht (tag y) ∧
          ∀ i < b, bit (tag x) i = bit (tag y) i := by
  classical
  let live : Set Ordinal.{u} :=
    {b | ∃ m, RoutedEligible ht bit tag label active route x b m}
  let index (b : Ordinal.{u}) : ℕ := if h : b ∈ live then h.choose else 0
  have routed {b : Ordinal.{u}} (hb : b ∈ live) :
      RoutedEligible ht bit tag label active route x b (index b) := by
    simpa only [index, dif_pos hb] using hb.choose_spec
  have index_eq {b : Ordinal.{u}} {m : ℕ}
      (hb : RoutedEligible ht bit tag label active route x b m) : index b = m :=
    unique b (tag x) _ m (routed ⟨m, hb⟩).2.2.2 hb.2.2.2
  let dest (b : Ordinal.{u}) := route b (index b)
  let candidates (b : Ordinal.{u}) := menu b (index b)
  have eligible {b : Ordinal.{u}} (hb : b ∈ live) :
      Eligible ht bit tag label live dest x b := ⟨hb, (routed hb).2⟩
  obtain ⟨y, hy, below, cap, retain, grows, separates, lower⟩ :=
    parent_exists ht bit tag label live dest candidates
      (fun b hb => lim b _ (routed hb).1)
      (fun b hb => old b _ (routed hb).1)
      (fun b hb => cut b _ (routed hb).1)
      split
      (fun b hb => productive b _ (routed hb).1)
      x g (eligible ⟨n, atMarker⟩)
      (fun b hb => largest b _ (routed hb.1))
  have inMenu : y ∈ menu g n := by
    simpa only [candidates, index_eq atMarker] using hy
  refine ⟨y, inMenu, below, cap, retain, grows, separates, ?_⟩
  intro b m hb hne
  obtain ⟨ey, high, same⟩ := lower b (eligible ⟨m, hb⟩) hne
  have next : RoutedEligible ht bit tag label active route y b m := by
    refine ⟨hb.1, ey.2.1, ey.2.2.1, ?_⟩
    simpa only [dest, index_eq hb] using ey.2.2.2
  exact ⟨next, high, same⟩

end Erdos601.RoutedRepair

#print axioms Erdos601.RoutedRepair.routed_parent_exists

