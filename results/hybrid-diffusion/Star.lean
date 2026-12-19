import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
theorem AstraLive.star_pair (a b x y z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) :
  0 ≤ a*b/(a+b) ∧
  a*(x-z)^2 + b*(y-z)^2 =
    a*b/(a+b)*(x-y)^2 + (a+b)*(z-(a*x+b*y)/(a+b))^2 := by
  constructor
  · exact div_nonneg (mul_nonneg ha hb) (le_of_lt hs)
  · field_simp [ne_of_gt hs] <;> ring
