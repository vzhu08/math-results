import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

open ContinuousLinearMap
namespace SmallRows

variable {K R X : Type*} [RCLike K]
  [NormedAddCommGroup R] [NormedSpace K R]
  [NormedAddCommGroup X] [NormedSpace K X]

/-- The row map T can be discontinuous in the coefficient norm. -/
def Domain (T : R →ₗ[K] X) (u : X →L[K] K) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖u (T a)‖ ≤ C * ‖a‖

/-- Arbitrarily small rows giving a fixed strict evaluation threshold. -/
def Witness (T : R →ₗ[K] X) (w : X →L[K] K) (b : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ a, ‖T a‖ ≤ 1 ∧ ‖a‖ ≤ t ∧ b < ‖w (T a)‖

end SmallRows
