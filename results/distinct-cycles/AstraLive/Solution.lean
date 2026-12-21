import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AstraLive

theorem parity_sign (n u v a b : ℝ) (hn : 8001 ≤ n)
    (hu : n^2 * u + 2*a ≤ 1/5)
    (hv : (n-1)^2 * v + 2*b ≤ 1/5)
    (hb : -(9/2) ≤ b)
    (hs : 2/9 ≤ a+b) : u+v < 0 := by
  have ht : 0 ≤ 2*n - 1 := by linarith only [hn]
  have hu' := mul_le_mul_of_nonneg_right hu (sq_nonneg (n - 1))
  have hv' := mul_le_mul_of_nonneg_right hv (sq_nonneg n)
  have hs' := mul_le_mul_of_nonneg_right hs (sq_nonneg (n - 1))
  have hb' := mul_le_mul_of_nonneg_right hb ht
  apply lt_of_not_ge
  intro h
  have hp : 0 ≤ n^2 * (n-1)^2 * (u+v) :=
    mul_nonneg (mul_nonneg (sq_nonneg n) (sq_nonneg (n - 1))) h
  linarith only [hu', hv', hs', hb', hp, hn, sq_nonneg (n - 8001)]

end AstraLive
