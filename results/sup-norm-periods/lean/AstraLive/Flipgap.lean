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

theorem flipgap_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ) (L : G → ℝ) (symm : ∀ d, L (-d) = L d)
    (η : ℝ) (gap : ∀ a d i, 0 < L d - (x (a+d) i - x a i) → η ≤ L d - (x (a+d) i - x a i))
    (i : Fin n) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∀ a d, 0 < L d - (s*x (a+d) i - s*x a i) → η ≤ L d - (s*x (a+d) i - s*x a i) := by
  intro a d h
  rcases hs with rfl | rfl
  · simp only [one_mul] at h ⊢
    exact gap a d i h
  · have hg := gap (a + d) (-d) i
    rw [symm d, add_neg_cancel_right] at hg
    have he : L d - (-1 * x (a + d) i - -1 * x a i) =
        L d - (x a i - x (a + d) i) := by ring
    rw [he] at h ⊢
    exact hg h

end SupPeriods
