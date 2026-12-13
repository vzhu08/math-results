module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Closed forms for the node reliability of a singly subdivided star. -/

noncomputable section
namespace NodeReliability

/-- Reliability in the operating probability variable. -/
def curve (m : ℕ) (p : ℝ) : ℝ :=
  1 - 2*(1-p) + 2*(1-p)^2 - (1-p)^3 + (1-p)^(m+1) +
    (m:ℝ)*(1-p)^(m+2) - ((m:ℝ)+1)*(1-p)^(m+3)

/-- Second derivative, expressed in the failure probability variable. -/
def D (m : ℕ) (q : ℝ) : ℝ :=
  4 - 6*q + ((m:ℝ)+1)*q^(m-1)*
    ((m:ℝ) + (m:ℝ)*((m:ℝ)+2)*q - ((m:ℝ)+2)*((m:ℝ)+3)*q^2)

end NodeReliability
