import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Sqrt
open Finset
namespace AstraLive

def gradientIdentity (n : ℕ) (h : ℝ) : Prop :=
  ∃ (R : ℝ) (c γ : ℕ → ℝ) (w : ℕ → ℕ → ℝ),
    0 < R ∧ (∀ i, 0 ≤ c i) ∧ (∀ i j, 0 ≤ w i j) ∧
    ∀ (x : ℝ) (g f : ℕ → ℝ),
      let X := fun i : ℕ => x - h * ∑ l ∈ range i, g l
      let I := range (n+1)
      (∑ j ∈ I, c j * (-2 * f j + 2 * g j * X j - (g j)^2)) +
      (∑ i ∈ I, ∑ j ∈ I, w i j *
          (2 * (f i - f j) - 2 * g j * (X i - X j) - (g i - g j)^2)) +
      (x - ∑ j ∈ I, γ j * g j)^2 + 2 * R * f n = x^2

/- Position traces only matter through n. -/
def Trace (n : ℕ) (h : ℝ) (g A : ℕ → ℝ) : Prop :=
  A 0 = g 0 ∧ ∀ i < n, A (i+1) = A i + (h-1)*g i + g (i+1)

noncomputable def mass (n : ℕ) (c g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), c i * g i

noncomputable def cut (k : ℕ) (i : ℕ) : ℝ := if i < k then 1 else 0

noncomputable def last (n : ℕ) (i : ℕ) : ℝ := if i = n then 1 else 0

noncomputable def weight (n k : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range k, w n j

def Polar (n : ℕ) (h R : ℝ) (c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ (g A v B : ℕ → ℝ) (a b : ℝ), Trace n h g A → Trace n h v B →
    mass n c g * mass n c v =
      R * (g n * B n + v n * A n - g n * v n) +
      a * (mass n c v - R * v n) + b * (mass n c g - R * g n) +
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j *
        ((g i - g j) * (B i - b) + (v i - v j) * (A i - a))

structure Data (n : ℕ) (h R : ℝ) (c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  ratepos : 0 < R
  cp : ∀ i, 0 ≤ c i
  wp : ∀ i j, 0 ≤ w i j
  total : mass n c (fun _ => 1) = R
  rate : R = 1 + 2 * (n : ℝ) * h
  polar : Polar n h R c w

/- Terminal and cut conditions for the asymptotic argument. -/
def estimates (n : ℕ) (h R t : ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n →
    ∃ C : ℝ,
      h * ((n : ℝ) - k + 1) * weight n k w ≤
        R * h * k - (R - (1 + h * ((k : ℝ) - 1))) * C ∧
      h * k * t - weight n k w ≤ C * t

end AstraLive
