import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Ordinal.Exponential

namespace Erdos601.OrdinalReencoding

open Ordinal Order
open scoped Ordinal

universe u

/-- Below the first positive fixed point, the exponent in a leading base expansion
is strictly smaller than the ordinal being encoded. -/
theorem lt_power_below_fixed {b x : Ordinal.{u}} (hb : 1 < b)
    (hx : x < nfp (b ^ ·) 1) : x < b ^ x := by
  have normal := isNormal_opow hb
  apply normal.strictMono.le_apply.lt_of_ne
  intro fixed
  have hx0 : x ≠ 0 := by
    intro zero
    subst x
    simp at fixed
  have hleast := nfp_le_fp normal.monotone (one_le_iff_ne_zero.mpr hx0) fixed.symm.le
  exact (not_lt_of_ge hleast) hx

private theorem leading_lower_bound {b e c tail : Ordinal.{u}} (hc : 0 < c) :
    b ^ e ≤ b ^ e * c + tail := by
  calc
    b ^ e = b ^ e * 1 := (mul_one _).symm
    _ ≤ b ^ e * c := mul_le_mul_right (one_le_iff_pos.mpr hc) _
    _ ≤ b ^ e * c + tail := le_self_add

/-- The lexicographic comparison used at the first differing term in a
base expansion remains valid after changing the base and re-encoding the digits. -/
theorem leading_term_compare {b e e' c c' tail tail' : Ordinal.{u}}
    (hc : c < b) (hrest : tail < b ^ e) (hc' : 0 < c')
    (different : e < e' ∨ e = e' ∧ c < c' ∨ e = e' ∧ c = c' ∧ tail < tail') :
    b ^ e * c + tail < b ^ e' * c' + tail' := by
  rcases different with earlier | ⟨rfl, smaller⟩ | ⟨rfl, rfl, smaller⟩
  · exact (opow_mul_add_lt_opow hc hrest earlier).trans_le (leading_lower_bound hc')
  · exact (opow_mul_add_lt_opow_mul hrest smaller).trans_le le_self_add
  · exact (isNormal_add_right _).strictMono smaller

/-- Evaluating a normalized leading digit with an exponent below the first
positive fixed point stays below that fixed point. -/
theorem leading_term_below_fixed {b e c tail : Ordinal.{u}} (hb : 1 < b)
    (he : e < nfp (b ^ ·) 1) (hc : c < b) (hrest : tail < b ^ e) :
    b ^ e * c + tail < nfp (b ^ ·) 1 := by
  simpa only [nfp_fp (isNormal_opow hb)] using opow_mul_add_lt_opow hc hrest he

/-- For a normalized leading term, the comparison with a fixed point reduces
to the leading exponent, with the equality case determined by the actual digit
and tail. This also applies to fixed points other than the first one. -/
theorem leading_term_vs_fixed {b F e c tail : Ordinal.{u}} (hb : 1 < b)
    (fixed : b ^ F = F) (cpos : 0 < c) (digit : c < b) (rest : tail < b ^ e) :
    (b ^ e * c + tail < F ↔ e < F) ∧
      (F < b ^ e * c + tail ↔ F < e ∨ F = e ∧ (1 < c ∨ 0 < tail)) := by
  have power := (isNormal_opow hb).strictMono
  have smaller : e < F → b ^ e * c + tail < F := by
    intro he
    simpa only [fixed] using opow_mul_add_lt_opow digit rest he
  have larger : F < e → F < b ^ e * c + tail := by
    intro he
    rw [← fixed] at he ⊢
    rw [fixed] at he
    exact (power he).trans_le (leading_lower_bound cpos)
  have same : e = F → F ≤ b ^ e * c + tail := by
    rintro rfl
    simpa only [fixed] using (leading_lower_bound (b := b) (e := e) (tail := tail) cpos)
  constructor
  · refine ⟨fun h => ?_, smaller⟩
    rcases lt_trichotomy e F with hlt | heq | hgt
    · exact hlt
    · exact False.elim ((not_lt_of_ge (same heq)) h)
    · exact False.elim ((not_lt_of_ge (larger hgt).le) h)
  · rcases lt_trichotomy F e with hlt | rfl | hgt
    · exact ⟨fun _ => Or.inl hlt, fun _ => larger hlt⟩
    · simp only [lt_irrefl, false_or, true_and, fixed]
      constructor
      · intro h
        by_cases one : 1 < c
        · exact Or.inl one
        · have eqOne : c = 1 := le_antisymm (le_of_not_gt one) (one_le_iff_pos.mpr cpos)
          subst c
          exact Or.inr (by simpa only [mul_one, lt_add_iff_pos_right] using h)
      · rintro (one | positive)
        · have pos : 0 < F := fixed ▸ opow_pos F (zero_lt_one.trans hb)
          calc
            F = F * 1 := (mul_one F).symm
            _ < F * c := (isNormal_mul_right pos).strictMono one
            _ ≤ F * c + tail := le_self_add
        · calc
            F ≤ F * c := by simpa using mul_le_mul_right (one_le_iff_pos.mpr cpos) F
            _ < F * c + tail := lt_add_of_pos_right _ positive
    · exact ⟨fun h => False.elim ((not_lt_of_ge (smaller hgt).le) h), by
        rintro (h | ⟨h, _⟩)
        · exact False.elim ((not_lt_of_ge hgt.le) h)
        · exact False.elim (hgt.ne h.symm)⟩

end Erdos601.OrdinalReencoding

#print axioms Erdos601.OrdinalReencoding.lt_power_below_fixed
#print axioms Erdos601.OrdinalReencoding.leading_term_compare
#print axioms Erdos601.OrdinalReencoding.leading_term_below_fixed
#print axioms Erdos601.OrdinalReencoding.leading_term_vs_fixed

