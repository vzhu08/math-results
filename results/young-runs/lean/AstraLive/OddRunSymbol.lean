import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

namespace YoungRuns

/-- Critical positive value for the odd-run generating series. -/
noncomputable def criticalH : ℝ := Real.sqrt 2 - 1

/-- The signed kernel of one run direction in the odd-run model. -/
noncomputable def oddDenominator (z : ℂ) : ℂ := 1 + z - z * z

noncomputable def oddSymbol (z : ℂ) : ℂ := z / oddDenominator z

end YoungRuns
