import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Derivative

namespace YoungRuns

open scoped BigOperators

variable {K : Type*} [Field K]

/-- A homogeneous forward recurrence holding on an arbitrary tail. -/
def EventuallyPRecursive (a : ℕ → K) : Prop :=
  ∃ (N r : ℕ) (p : ℕ → Polynomial K),
    (∃ i ≤ r, p i ≠ 0) ∧
    ∀ n ≥ N, ∑ i ∈ Finset.range (r + 1), (p i).eval (n : K) * a (n + i) = 0

/-- The Euler derivative of an ordinary formal power series. -/
noncomputable def euler (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.X * PowerSeries.derivative F

/-- Evaluate a scalar polynomial at the Euler derivative. -/
noncomputable def evalEuler (p : Polynomial K) (F : PowerSeries K) : PowerSeries K :=
  ∑ k ∈ p.support, p.coeff k • (euler^[k]) F

/-- Stretch a coefficient sequence by replacing the series variable by its `d`-th power. -/
noncomputable def stretch (d : ℕ) (a : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun n => if d ∣ n then a (n / d) else 0

end YoungRuns
