import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace NonnegativeControl
def rot (z : ℂ) (x : ℕ → ℂ) (i : ℕ) := x i / z^i
def stepSeq (z : ℂ) (x : ℕ → ℂ) (i : ℕ) := x (i+1) - z * x i

def annih : List ℂ → (ℕ → ℂ) → Prop
  | [], x => ∀ i, x i = 0
  | z :: zs, x => annih zs (stepSeq z x)

def eflow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑' k : ℕ, (s ^ k * (A ^ k) i j) / (Nat.factorial k : ℝ)

def band {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  sSup {b : ℝ | ∃ z : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i : Fin n,
    (∑ j : Fin n, (A i j : ℂ) * v j) = z * v i) ∧ b = |z.im|}

end NonnegativeControl
