import AstraLive.OscMatrix
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
namespace NonnegativeControl

variable {n : ℕ}

def eigen (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i : Fin n,
    (∑ j : Fin n, (A i j : ℂ) * v j) = z * v i

def freqSet (A : Matrix (Fin n) (Fin n) ℝ) :=
  {b : ℝ | b = 0 ∨ (0 < b ∧ ∃ a : ℝ, eigen A a ∧ eigen A (a + b * Complex.I))}

def periodicFlow (A : Matrix (Fin n) (Fin n) ℝ) :=
  ∃ P : ℝ, 0 < P ∧ eflow A P = 1

def width (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  classical
  exact if periodicFlow A then (0 : ℝ) else sSup (freqSet A)

def ray (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) (s : ℝ) :=
  (eflow A s).mulVec B

def cyclicCol (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) :=
  LinearIndependent ℝ (fun j : Fin n => (A ^ j.val).mulVec B)

def admissible (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) (T : ℝ)
    (p : (Fin n → ℝ) →L[ℝ] ℝ) :=
  p ≠ 0 ∧ ∀ t ∈ Set.Icc 0 T, 0 ≤ p (ray A B t)

def regularInput (S : ℝ) (μ : MeasureTheory.Measure ℝ) :=
  ∃ g : ℝ → ℝ, Measurable g ∧ (∃ M : ℝ, ∀ s, 0 ≤ g s ∧ g s ≤ M) ∧
    μ = (MeasureTheory.volume.restrict (Set.Icc 0 S)).withDensity
      (fun s => ENNReal.ofReal (g s))

def reaches (A : Matrix (Fin n) (Fin n) ℝ) (B x y : Fin n → ℝ)
    (S : ℝ) (μ : MeasureTheory.Measure ℝ) :=
  0 ≤ S ∧ MeasureTheory.IsFiniteMeasure μ ∧ μ (Set.Icc 0 S)ᶜ = 0 ∧
    ∀ i : Fin n, y i = (eflow A S).mulVec x i + ∫ s, ray A B s i ∂μ

end NonnegativeControl
