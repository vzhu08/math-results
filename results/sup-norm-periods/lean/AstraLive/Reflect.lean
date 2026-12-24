import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SupPeriods

theorem reflect_full {n : ℕ} (i : Fin n) :
    let R := fun z : Fin n → ℝ => fun j => if j = i then -z j else z j
    Function.Involutive R ∧ ∀ x y, dist (R x) (R y) = dist x y := by
  intro R
  have hinv : Function.Involutive R := by
    intro x
    funext j
    by_cases h : j = i <;> simp [R, h]
  have hle : ∀ x y, dist (R x) (R y) ≤ dist x y := by
    intro x y
    apply (dist_pi_le_iff dist_nonneg).2
    intro j
    have hj := (dist_pi_le_iff dist_nonneg).1 (le_refl (dist x y)) j
    by_cases h : j = i
    · simpa [R, h, Real.dist_eq, neg_sub_neg, abs_sub_comm] using hj
    · simpa [R, h] using hj
  refine ⟨hinv, fun x y => le_antisymm (hle x y) ?_⟩
  simpa only [hinv x, hinv y] using hle (R x) (R y)

end SupPeriods
