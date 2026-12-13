module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Hager
open Polynomial

/-- Exactness through degree d with n quadrature nodes on [-1,1]. -/
def Exact {n : ℕ} (t w : Fin n → ℝ) (d : ℕ) : Prop :=
  ∀ q : ℝ[X], q.natDegree ≤ d →
    (∫ x in (-1 : ℝ)..1, q.eval x) = ∑ i, w i * q.eval (t i)

/-- The monic polynomial with the specified nodes as roots. -/
def nodes {n : ℕ} (t : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (t i))

end Hager
