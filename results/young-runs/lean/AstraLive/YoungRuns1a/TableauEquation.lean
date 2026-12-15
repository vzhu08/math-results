import AstraLive.YoungRuns1a.Conjecture
import AstraLive.YoungRuns1a.Recurrence

namespace YoungRuns1a

open scoped BigOperators

/-- A recurrence contrary to Conjecture 1a forces a nonzero homogeneous
Euler differential equation for the actual tableau generating series. -/
theorem tableauSeries_eulerEquation (h : ¬ Conjecture1a) :
    ∃ (d : ℕ) (Q : Fin (d + 1) → Polynomial ℂ), (∃ i, Q i ≠ 0) ∧
      (∑ i, eulerPolynomial (Q i) tableauSeries * PowerSeries.X ^ shiftThree i) = 0 := by
  exact recurrence_to_eulerEquation (not_not.mp h)

end YoungRuns1a
