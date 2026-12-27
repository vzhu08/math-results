import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem WirePlacement.modular_error_floor
    (k B Q : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (ε gap : ℝ) (he : 0 ≤ ε) :
    let t := (Q : ℝ) / (k * (B : ℝ) + Q)
    let a := Real.log (1 + 3 * ε ^ k) / Real.log 2
    let L := gap - Real.log k / Real.log 2
    0 ≤ L →
    (a < t → (t - a) * L * Real.log 2 ≤
      -((t - a) * Real.log (t - a)) - a * Real.log a -
        (1 - t) * Real.log (1 - t)) →
    t * (L * Real.log 2 - (1 + Real.log 2 - Real.log t)) ≤
      3 * ε ^ k * L := by
  intro t a L hL ent
  have hp : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hden : 0 < (k : ℝ) * B + Q := add_pos_of_nonneg_of_pos (by positivity) hp
  have ht : 0 < t := div_pos hp hden
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_left (by positivity))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he' : 0 ≤ 3 * ε ^ k := by positivity
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg (by linarith)) h2.le
  have hlog : a * Real.log 2 ≤ 3 * ε ^ k := by
    unfold a
    rw [div_mul_cancel₀ _ h2.ne']
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * ε ^ k by positivity)]
  have tangent (x c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) :
      -(x * Real.log x) ≤ c - x - x * Real.log c := by
    rcases hx.eq_or_lt with rfl | hx
    · simpa using hc.le
    have h := Real.log_le_sub_one_of_pos (div_pos hc hx)
    rw [Real.log_div hc.ne' hx.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub x (c / x), mul_div_cancel₀ _ hx.ne'] at h'
    linarith only [h']
  have hcost : (t-a)*L*Real.log 2 ≤ t * (1 + Real.log 2 - Real.log t) := by
    rcases lt_or_ge a t with h | h
    · have h₁ := tangent (t-a) (t/2) (sub_nonneg.mpr h.le) (by positivity)
      have h₂ := tangent a (t/2) ha (by positivity)
      have h₃ := tangent (1-t) 1 (sub_nonneg.mpr ht1) zero_lt_one
      rw [Real.log_div ht.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h₁ h₂
      rw [Real.log_one] at h₃
      linarith only [ent h, h₁, h₂, h₃]
    · have h₁ := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hL) h2.le
      have h₂ : Real.log t ≤ 0 := by linarith only [Real.log_le_sub_one_of_pos ht, ht1]
      exact h₁.trans (mul_nonneg ht.le (by linarith only [h2, h₂]))
  linarith only [hcost, mul_le_mul_of_nonneg_right hlog hL]
