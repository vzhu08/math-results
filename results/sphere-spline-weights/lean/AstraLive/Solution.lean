import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem SphereSpline.middle_mass (A B C I l0 la lb : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hE : 0 < B - C - A)
    (hd : 0 < 4 * A * B - (A + B - C) ^ 2)
    (hs : l0 + la + lb = 0)
    (h0 : I - (A * la + B * lb) = 0)
    (ha : I - (A * l0 + C * lb) = 1)
    (hb : I - (B * l0 + C * la) = 0) :
    I = -(B * (B - C - A)) / (4 * A * B - (A + B - C) ^ 2) ∧
    (B - C - A) / (4 * A) ≤ -I := by
  have hI : I = -(B * (B - C - A)) / (4 * A * B - (A + B - C) ^ 2) := by
    apply (eq_div_iff hd.ne').2
    linear_combination
      2 * A * B * C * hs + C * (A + B - C) * h0 +
        B * (A + C - B) * ha + A * (B + C - A) * hb
  refine ⟨hI, ?_⟩
  rw [hI, neg_div, neg_neg]
  apply (div_le_div_iff₀ (show 0 < 4 * A by linarith only [hA, hB]) hd).2
  linarith only [mul_nonneg hE.le (sq_nonneg (A + B - C))]
