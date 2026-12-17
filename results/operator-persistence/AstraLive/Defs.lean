import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The real space may be the underlying real space of a complex Banach space. -/
noncomputable section
namespace Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shadowing (T : E ≃L[ℝ] E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℤ → E,
    (∀ j, ‖x (j+1) - T (x j)‖ ≤ δ) → ∃ z : E, ∀ j : ℤ, ‖(T ^ j) z - x j‖ ≤ ε

def slice (T : E ≃L[ℝ] E) (M : ℝ) : Set E :=
  {b | ∀ j : ℤ, ‖(T ^ j) b‖ ≤ M}

def escapes (T : E ≃L[ℝ] E) (b : E) : Prop :=
  ∀ M : ℝ, ∃ j : ℤ, M < ‖(T ^ j) b‖

/-- The conclusion of the topological deletion step used in the paper. -/
def deletable (T : E ≃L[ℝ] E) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ h : E ≃ₜ {x : E // escapes T x}, ∀ x, ‖(h x).val - x‖ ≤ η

end Escape
