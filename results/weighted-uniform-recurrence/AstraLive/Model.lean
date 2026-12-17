import AstraLive.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace URec.Elim

abbrev W := ℕ → ℂ

/-- Polynomials with rational coefficients in the real and imaginary weight coordinates. -/
inductive Poly : (W → ℝ) → Prop
  | const (r : ℚ) : Poly (fun _ => (r:ℝ))
  | re (i : ℕ) : Poly (fun w => (w i).re)
  | im (i : ℕ) : Poly (fun w => (w i).im)
  | add {f g} : Poly f → Poly g → Poly (fun w => f w + g w)
  | sub {f g} : Poly f → Poly g → Poly (fun w => f w - g w)
  | mul {f g} : Poly f → Poly g → Poly (fun w => f w * g w)

/-- A finite Boolean combination of polynomial comparisons. -/
inductive Signs : (W → Prop) → Prop
  | le {f g} : Poly f → Poly g → Signs (fun w => f w ≤ g w)
  | neg {p} : Signs p → Signs (fun w => ¬p w)
  | conj {p q} : Signs p → Signs q → Signs (fun w => p w ∧ q w)
  | disj {p q} : Signs p → Signs q → Signs (fun w => p w ∨ q w)

end URec.Elim
