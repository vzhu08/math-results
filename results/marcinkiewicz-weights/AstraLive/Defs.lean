import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

noncomputable section
open Finset

namespace BlockWeight

structure Weight (φ : ℕ → ℝ) : Prop where
  mono : Monotone φ
  zero : φ 0 = 0
  one : φ 1 = 1

def Unbounded (φ : ℕ → ℝ) : Prop := ∀ C : ℝ, ∃ n, C < φ n

def Thin (φ : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ n : ℕ, φ n < n * r

def step (φ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 =>
    let a := step φ n
    let d := min a.2 ((φ (n+1) - a.1) / 2)
    (a.1 + d, d)

def coeff (φ : ℕ → ℝ) (i : ℕ) := (step φ (i+1)).2

def Saturates (φ d : ℕ → ℝ) : Prop :=
  (∀ i, 0 < d i) ∧
  (∀ s : Finset ℕ, ∑ i ∈ s, d i ≤ φ s.card) ∧
  ∀ (m : ℕ) (r : ℝ), r < 1 → ∃ s : Finset ℕ, (∀ i ∈ s, m ≤ i) ∧
    s.Nonempty ∧ r * φ s.card < ∑ i ∈ s, d i

variable {𝕜 : Type} [RCLike 𝕜] {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]

def Bounds (φ : ℕ → ℝ) (x : ∀ i, E i) (r : ℝ) : Prop :=
  ∀ s : Finset ℕ, ∑ i ∈ s, ‖x i‖ ≤ r * φ s.card

def blockNorm (φ : ℕ → ℝ) (x : ∀ i, E i) : ℝ := sInf {r | Bounds φ x r}

variable [∀ i, NormedSpace 𝕜 (E i)]

def domain (φ : ℕ → ℝ) (ν : ℕ ↪ ℕ) (f : ∀ j, E (ν j) →L[𝕜] 𝕜) :
    Set (∀ i, E i) :=
  {x | (∃ r, Bounds φ x r) ∧ Summable (fun j => ‖f j (x (ν j))‖)}

def distance (φ : ℕ → ℝ) (z : ∀ i, E i) (D : Set (∀ i, E i)) : ℝ :=
  sInf ((fun x => blockNorm φ (z - x)) '' D)

end BlockWeight
