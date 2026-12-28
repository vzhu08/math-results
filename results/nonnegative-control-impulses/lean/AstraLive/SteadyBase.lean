import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace NonnegativeControl
open MeasureTheory Real

abbrev State (d : ℕ) := ℝ × (Option (Fin d) → ℂ)
def rho := 3 - 2 * Real.sqrt 2
def phase (u : ℝ) := Complex.exp (u * Complex.I)
def horizon (N : ℕ) := (2 * (N : ℝ) + 1) * Real.pi
def site {N : ℕ} (k : Fin (N+1)) := Real.pi / 4 + 2 * Real.pi * k.val

variable {d : ℕ}

def freq (K : ℕ) (α : Fin d → ℝ) (j : Option (Fin d)) :=
  Option.elim j (1 : ℝ) (fun i => K + α i)

variable (β : Option (Fin d) → ℝ)

def eig (j : Option (Fin d)) := (-1 : ℂ) + β j * Complex.I
def flow (s : ℝ) (v : State d) : State d :=
  (Real.exp (-s) * v.1, fun j => Complex.exp (s * eig β j) * v.2 j)
def goal : State d := (1, fun j => -1 / eig β j)
def col (s : ℝ) : State d := flow β s (1, fun _ => 1)
def start (T : ℝ) := (rho * Real.exp T) • goal β
def reach (x : State d) (S : ℝ) (μ : Measure ℝ) :=
  0 ≤ S ∧ IsFiniteMeasure μ ∧ μ (Set.Icc 0 S)ᶜ = 0 ∧
    goal β = flow β S x + ∫ s, col β s ∂μ
def regular (S : ℝ) (μ : Measure ℝ) :=
  ∃ g : ℝ → ℝ, Measurable g ∧ (∃ M : ℝ, ∀ s, 0 ≤ g s ∧ g s ≤ M) ∧
    μ = (volume.restrict (Set.Icc 0 S)).withDensity (fun s => ENNReal.ofReal (g s))
def mass {N : ℕ} (k : Fin (N+1)) (w : Fin (N+1) → ℝ) :=
  (1-rho) * Real.exp (site k) * w k
def atoms {N : ℕ} (w : Fin (N+1) → ℝ) :=
  ∑ k, ENNReal.ofReal (mass k w) • Measure.dirac (site k)

end NonnegativeControl
