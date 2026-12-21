import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AstraLive

theorem diffusion_pulse (a b r s c t : ℝ) (ht : 0 < t) (hab : b < a)
    (hsmall : 2*t*(b + c*(a*r-b*s)*(r-s)) ≤ a-b) :
    t^2*c*(a*r-b*s)*(r-s) +
      (a - b*(1+t))*(1-(1+t)) ≤ -((a-b)/2)*t ∧
    -((a-b)/2)*t < 0 := by
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hsmall ht.le]
  · nlinarith only [mul_lt_mul_of_pos_right hab ht]

end AstraLive
