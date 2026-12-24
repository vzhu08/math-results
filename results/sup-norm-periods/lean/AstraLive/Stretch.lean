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

theorem stretch_full {n : ℕ} {X : Type} (x : X → Fin n → ℝ) (s : X → Fin n → Bool)
    (signs : ∀ u v, u ≠ v → ∃ i, (x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false) ∨
      (x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false))  :
    ∀ ε : ℝ, 0 < ε →
    let y := fun (u : X) (i : Fin n) => x u i + ε * (if s u i then (1:ℝ) else -1)
    ∀ u v, u ≠ v → dist (y u) (y v) = dist (x u) (x v) + 2*ε := by
  intro ε hε y u v huv
  apply le_antisymm
  · have h0 : 0 ≤ dist (x u) (x v) + 2 * ε :=
      add_nonneg dist_nonneg (mul_nonneg (by norm_num) hε.le)
    rw [dist_pi_le_iff h0]
    intro i
    have hx := le_refl (dist (x u) (x v))
    rw [dist_pi_le_iff dist_nonneg] at hx
    specialize hx i
    rw [Real.dist_eq, abs_le] at hx
    rw [Real.dist_eq, abs_le]
    constructor <;> cases hu : s u i <;> cases hv : s v i <;>
      simp [y, hu, hv] <;> linarith [hx.1, hx.2]
  · obtain ⟨i, hi⟩ := signs u v huv
    have hy := le_refl (dist (y u) (y v))
    rw [dist_pi_le_iff dist_nonneg] at hy
    refine le_trans ?_ (hy i)
    rw [Real.dist_eq]
    rcases hi with ⟨he, hu, hv⟩ | ⟨he, hv, hu⟩
    · refine le_trans ?_ (le_abs_self _)
      simp [y, hu, hv] <;> linarith
    · refine le_trans ?_ (neg_le_abs _)
      simp [y, hu, hv] <;> linarith

end SupPeriods
