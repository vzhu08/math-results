import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-! We index dimension n+1 by its n edges. All traces below are unnormalized. -/
noncomputable section
open Matrix Finset ComplexConjugate

namespace Wiener
abbrev V (n : ℕ) := Fin (n + 1)
abbrev Mat (n : ℕ) := Matrix (V n) (V n) ℂ
abbrev Vec (n : ℕ) := V n → ℝ

variable {n : ℕ}

def contract (X : Mat n) : Prop :=
  ∀ x : V n → ℂ, ∑ i, ‖(X *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2

def shift (n : ℕ) : Mat n :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

def admissible (A : ℝ) (X T : Mat n) : Prop :=
  contract X ∧ (∀ i j, j < i → X i j = 0) ∧ ‖X.trace‖ = A ∧
  contract T ∧ (∀ i j, j ≤ i → T i j = 0)

def value (X T : Mat n) : ℝ := ‖(X * Tᴴ).trace‖

def profile (A : ℝ) (t d : Vec n) : Prop :=
  (∑ i, t i) = A ∧ ∀ i, 0 ≤ t i ∧ 0 ≤ d i ∧ t i ^ 2 + d i ^ 2 = 1

def path (d : Vec n) : ℝ := ∑ i : Fin n, d i.castSucc * d i.succ

def neighbors (d : Vec n) (i : V n) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) 0 (fun k => d k.succ) i +
  Fin.cases (motive := fun _ => ℝ) 0 (fun k => d k.castSucc) i

def stationary (A : ℝ) (t d : Vec n) (l : ℝ) : Prop :=
  profile A t d ∧ 0 < l ∧
    ∀ i, 0 < t i ∧ 0 < d i ∧ t i * neighbors d i = l * d i

def sharp (n : ℕ) (A v : ℝ) : Prop :=
  (∃ X : Mat n, admissible A X (shift n) ∧ value X (shift n) = v) ∧
  ∀ X T : Mat n, admissible A X T → value X T ≤ v

end Wiener
