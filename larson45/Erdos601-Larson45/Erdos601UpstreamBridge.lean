import Erdos601Theorem
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
The definition below reproduces the graph property from the Formal Conjectures
Erdős 601 statement, commit 2f91d251c07f, lines 48–51:
https://github.com/google-deepmind/formal-conjectures/blob/2f91d251c07f/FormalConjectures/ErdosProblems/601.lean
Copyright 2026 The Formal Conjectures Authors, licensed under Apache License 2.0:
https://www.apache.org/licenses/LICENSE-2.0

The bridge proves the null-covering sufficient condition for that property.
It does not import the upstream module or give the complete classification.
-/

namespace Erdos601UpstreamBridge

open Ordinal
open scoped Cardinal Ordinal

universe u

def HasPathOrIndepSetOfType (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType,
    (∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
    (∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α)

theorem partition_iff_upstream_property (α : Ordinal.{u}) :
    Erdos601.Partition α ↔ HasPathOrIndepSetOfType α := by
  classical
  constructor
  · intro hp G
    by_cases hr : ∃ f : ℕ → α.ToType,
        Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))
    · exact Or.inl hr
    · obtain ⟨s, hs, ht⟩ := hp G hr
      refine Or.inr ⟨s, ?_, ht⟩
      exact fun _ hx _ hy _ ↦ hs hx hy
  · intro hp G hr
    obtain hpath | ⟨s, hs, ht⟩ := hp G
    · exact False.elim (hr hpath)
    · refine ⟨s, ?_, ht⟩
      intro x y hx hy hxy
      exact hs hx hy hxy.ne hxy

theorem null_covering_implies_upstream_property (α : Ordinal.{u})
    (hα : Order.IsSuccLimit α)
    (hsmall : α.card < Erdos601.cantorCovNull.{u} Erdos601.fairCoin) :
    HasPathOrIndepSetOfType α :=
  (partition_iff_upstream_property α).mp (Erdos601.null_covering_partition α hα hsmall)

/-- The null-covering hypothesis gives the positive relation at the exact
ordinal in the upstream Erdős–Hajnal–Milner threshold statement. -/
theorem threshold_of_aleph_one_lt_null_covering
    (hcov : (ℵ₁ : Cardinal.{u}) < Erdos601.cantorCovNull.{u} Erdos601.fairCoin) :
    HasPathOrIndepSetOfType ((ω₁ : Ordinal.{u}) ^ (ω + 2)) := by
  have hω : (ω : Ordinal.{u}) ≤ ω + 2 := le_self_add
  have hpos : (0 : Ordinal.{u}) < ω + 2 := Ordinal.omega0_pos.trans_le hω
  apply null_covering_implies_upstream_property
  · exact Ordinal.isSuccLimit_opow_left (Cardinal.isSuccLimit_omega 1) hpos.ne'
  · have hexp : ((ω : Ordinal.{u}) + 2).card ≤ ℵ₀ := by
      rw [Ordinal.card_add, Ordinal.card_omega0, Ordinal.card_ofNat]
      exact Cardinal.add_le_aleph0.mpr ⟨le_rfl, Cardinal.ofNat_le_aleph0⟩
    rw [Ordinal.card_opow_eq_of_omega0_le_left Ordinal.omega0_lt_omega_one.le hpos]
    have hbase : (ω₁ : Ordinal.{u}).card = ℵ₁ := by simp
    rw [hbase, max_eq_left (hexp.trans Cardinal.aleph0_lt_aleph_one.le)]
    exact hcov

#print axioms partition_iff_upstream_property
#print axioms null_covering_implies_upstream_property
#print axioms threshold_of_aleph_one_lt_null_covering

end Erdos601UpstreamBridge
