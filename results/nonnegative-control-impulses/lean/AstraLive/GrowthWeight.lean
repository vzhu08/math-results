import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace NonnegativeControl

noncomputable def weightAt (P : ℂ → Polynomial ℂ) (z : ℂ) (t : ℝ) :=
  Real.exp (z.re*t) * ‖(P z).eval (t:ℂ)‖

end NonnegativeControl
