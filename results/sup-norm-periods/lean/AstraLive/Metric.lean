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

theorem metric_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) :
    let L := fun a => dist (x a) (x 0)
    L 0 = 0 ∧ (∀ d, d ≠ 0 → 0 < L d) ∧ (∀ d, L (-d) = L d) ∧
    (∀ a b, dist (x a) (x b) = L (a-b)) ∧ (∀ a b, L (a+b) ≤ L a + L b) ∧
    (∀ d v, |L (v+d) - L v| ≤ L d) := by
  intro L
  have hdist : ∀ a b : G, dist (x a) (x b) = L (a - b) := by
    intro a b
    simpa only [L, sub_eq_add_neg, add_neg_cancel] using (ht a b (-b)).symm
  have hneg : ∀ d : G, L (-d) = L d := by
    intro d
    simpa only [L, zero_sub] using (hdist 0 d).symm.trans (dist_comm (x 0) (x d))
  have hsum : ∀ a b : G, L (a + b) ≤ L a + L b := by
    intro a b
    have h := dist_triangle (x (a + b)) (x b) (x 0)
    rw [hdist (a + b) b, add_sub_cancel_right] at h
    exact h
  refine ⟨dist_self _, ?_, hneg, hdist, hsum, ?_⟩
  · intro d hd
    exact dist_pos.mpr (fun h => hd (hx h))
  · intro d v
    have h₁ := hsum v d
    have h₂ := hsum (v + d) (-d)
    rw [← sub_eq_add_neg, add_sub_cancel_right, hneg] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end SupPeriods
