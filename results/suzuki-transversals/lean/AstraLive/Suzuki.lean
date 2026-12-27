import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace SuzukiTransversal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

def shift (θ : ℕ) (c x t : F) : F := x ^ θ * t + c * t ^ (θ+1)

def nbr (θ : ℕ) (c : F) (u : F × F) (t : F) : F × F :=
  (u.1 + t, u.2 + shift θ c u.1 t)

def Cross (F : Type) [Field F] [Fintype F] (θ : ℕ) : Prop :=
  ∀ (c : F) (Y Z : Finset (F × F)),
    Fintype.card F ^ 2 < 2 * Y.card + Z.card →
    Fintype.card F ^ 2 < Y.card + 2 * Z.card →
    ∃ u ∈ Y, ∃ t : F, t ≠ 0 ∧ (nbr θ c u t ∈ Z ∨ nbr θ (c+1) u t ∈ Z)

def graphOp (θ : ℕ) (c : F) (w : F × F → ℝ) (u : F × F) : ℝ :=
  ∑ t ∈ univ.erase (0 : F), (w (nbr θ c u t) + w (nbr θ (c+1) u t))

def modeOp (θ : ℕ) (c : F) (χ : F → ℝ) (g : F → ℝ) (x : F) : ℝ :=
  ∑ t ∈ univ.erase (0 : F),
    ((χ (shift θ c x t) + χ (shift θ (c+1) x t)) * g (x+t))

end SuzukiTransversal
