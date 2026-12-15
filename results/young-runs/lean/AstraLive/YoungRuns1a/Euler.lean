import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Derivative

namespace YoungRuns1a

open scoped BigOperators Polynomial
open Polynomial

variable {K : Type*} [Field K]

/-- A nontrivial polynomial recurrence with a possibly exceptional initial segment. -/
def EventuallyPRecursive (a : ℕ → K) : Prop :=
  ∃ (d N : ℕ) (p : Fin (d + 1) → Polynomial K),
    (∃ i, p i ≠ 0) ∧
    ∀ n ≥ N, ∑ i, (p i).eval (n : K) * a (n + i.val) = 0

def spreadThree (a : ℕ → K) (m : ℕ) : K :=
  if 3 ∣ m then a (m / 3) else 0

def shiftThree {d : ℕ} (i : Fin (d + 1)) : ℕ := 3 * (d - i.val)

/-- The coefficient of degree `m` of `∑ t^(3(d-i)) Qᵢ(θ) F(t)`, with
`θ = t d/dt`. Each coefficient polynomial acts on the unshifted degree. -/
def eulerCoeff {d : ℕ} (Q : Fin (d + 1) → Polynomial K) (f : ℕ → K) (m : ℕ) : K :=
  ∑ i, if shiftThree i ≤ m then
    (Q i).eval ((m - shiftThree i : ℕ) : K) * f (m - shiftThree i) else 0

open PowerSeries in
/-- The Euler derivative `t d/dt` on formal power series. -/
noncomputable def euler (f : PowerSeries K) : PowerSeries K := derivative f * PowerSeries.X

/-- A polynomial applied to the Euler derivative. -/
noncomputable def eulerPolynomial (P : Polynomial K) (f : PowerSeries K) : PowerSeries K :=
  ∑ k ∈ P.support, P.coeff k • (euler^[k] f)

end YoungRuns1a
