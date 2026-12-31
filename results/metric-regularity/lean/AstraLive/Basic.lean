import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Sharp
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable (F : X → Set Y) (x₀ : X) (y₀ : Y)

def Lift (f : X → Y) (a : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (x : X) (b : Y), dist x x₀ < d → dist b y₀ < d →
    ∀ y ∈ F x, ∀ R : ℝ, 0 < R → dist b (y + f x) < a * R →
      ∃ z : X, dist z x < R ∧ b - f z ∈ F z

def Rate (f : X → Y) (s : ℝ) : Prop :=
  (∀ a : ℝ, 0 < a → a < s → Lift F x₀ y₀ f a) ∧ (∀ a : ℝ, s < a → ¬ Lift F x₀ y₀ f a)

def Hole (ρ ε : ℝ) (c : X) (D : ℝ) (u : Y) : Prop :=
  0 < D ∧ 2 * D ≤ dist c x₀ ∧ dist c x₀ < ε ∧ ‖u‖ ≤ 1 ∧
  ∃ v ∈ F c, ∃ w : Y, dist w y₀ < ε ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      dist w (v + t • (D • u)) < (ρ - t + ε) * D ∧
      ∀ z : X, dist z c < D → w - t • ((D - dist z c) • u) ∉ F z

end Sharp
