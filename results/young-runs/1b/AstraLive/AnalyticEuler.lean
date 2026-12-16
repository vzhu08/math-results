import AstraLive.OddRunEuler
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace YoungRuns

/-- The complex sum of the ordinary power series. -/
noncomputable def realizeSeries (F : PowerSeries ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n F * z ^ n

/-- Summability on a closed disk with all polynomial weights. -/
def WeightedSummable (F : PowerSeries ℂ) (r : ℝ) : Prop :=
  ∀ k : ℕ, Summable fun n : ℕ => (n : ℝ) ^ k * ‖PowerSeries.coeff n F‖ * r ^ n

/-- Analytic Euler derivative on functions of a complex variable. -/
noncomputable def analyticEuler (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

end YoungRuns
