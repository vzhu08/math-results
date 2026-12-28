import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary
def rate (n : ℕ) : ℝ := ((n : ℝ) * Real.pi) ^ 2
def sign (n : ℕ) : ℝ := (-1 : ℝ) ^ (n + 1)
def φ (n : ℕ) (s : ℝ) : ℝ := Real.exp (-rate n * s)
def poly (q : ℕ → ℝ) (i : Bool) (s : ℝ) : ℝ :=
  ∑' n : ℕ, (if i then sign n else 1) * q n * φ n s
def Bound (B : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ B n) ∧ ∀ d : ℝ, 0 < d → Summable (fun n : ℕ => B n * φ n d)
def Feasible (c : ℝ) (b : ℕ → ℝ) (T : ℝ) (μ : Bool → Measure ℝ) : Prop :=
  (∀ i, IsFiniteMeasure (μ i) ∧ μ i (Icc 0 T)ᶜ = 0) ∧
  ∀ n : ℕ, 0 < n →
    (∫ s, φ n s ∂(μ false)) + sign n * (∫ s, φ n s ∂(μ true)) =
      (1 + sign n) * c / rate n - b n * φ n T
end HeatBoundary
