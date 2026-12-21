import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AstraLive

theorem fibre_energy (a b c u d h : ℝ) (ha : 0 < a)
    (hu : 2*a*u = (a+b)*c)
    (hm : h*d + (a*u-b*c)*(u-c) ≥ 0) :
    (a-b)^2*c^2 ≤ 4*a*h*d := by
  apply sub_nonneg.mp
  calc
    0 ≤ 4*a * (h*d + (a*u-b*c)*(u-c)) :=
      mul_nonneg (by positivity) hm
    _ = 4*a*h*d - (a-b)^2*c^2 + (2*a*u - (a+b)*c)^2 := by ring
    _ = 4*a*h*d - (a-b)^2*c^2 := by
      rw [hu, sub_self]
      ring

end AstraLive
