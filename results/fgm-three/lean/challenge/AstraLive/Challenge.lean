import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

namespace Convex19

/-- The weighted minimum and its equality case, assuming the interpolation
bound, the row-sum decomposition and the kernel property of the slack.
Here M and Q denote the corresponding quadratic forms evaluated on g. -/
theorem weighted_minimum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g₀ g₁ g₂ g₃ s : E) (c r₀ r₁ r₂ r₃ M Q : ℝ)
    (hc : 0 < c)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hr : r₀ + r₁ + r₂ + r₃ = 10000 * c)
    (hs : s = (9 : ℝ) • g₀ + (23 : ℝ) • g₁ +
      (49 : ℝ) • g₂ + (19 : ℝ) • g₃)
    (hinterp : M ≤ ⟪x, s⟫)
    (hrow : 200 * M - c * ‖s‖ ^ 2 =
      r₀ * ‖g₀‖ ^ 2 + r₁ * ‖g₁‖ ^ 2 +
      r₂ * ‖g₂‖ ^ 2 + r₃ * ‖g₃‖ ^ 2 + Q)
    (hQ : 0 ≤ Q)
    (hker : Q = 0 → g₁ = g₀ ∧ g₂ = g₀ ∧ g₃ = g₀) :
    let t := min (min (‖g₀‖ ^ 2) (‖g₁‖ ^ 2))
      (min (‖g₂‖ ^ 2) (‖g₃‖ ^ 2))
    c ^ 2 * t ≤ ‖x‖ ^ 2 ∧
      (‖x‖ ^ 2 = c ^ 2 * t ↔
        g₁ = g₀ ∧ g₂ = g₀ ∧ g₃ = g₀ ∧ x = c • g₀) := by
  sorry

end Convex19
