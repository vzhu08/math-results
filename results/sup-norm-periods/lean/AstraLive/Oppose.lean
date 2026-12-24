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

theorem oppose_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b)) (a b u : G) (i : Fin n)
    (one : x (u+a) i - x u i = L a)
    (two : x u i - x (u+b) i = L b) :
    L (a-b) = L a + L b := by
  have hab : dist (x (u+a)) (x (u+b)) = L (a-b) := by
    rw [metric, add_sub_add_left_eq_sub]
  have ha : dist (x (u+a)) (x u) = L a := by
    rw [metric, add_sub_cancel_left]
  have hb : dist (x u) (x (u+b)) = L b := by
    rw [dist_comm, metric, add_sub_cancel_left]
  have upper := dist_triangle (x (u+a)) (x u) (x (u+b))
  rw [hab, ha, hb] at upper
  have lower := norm_le_pi_norm (x (u+a) - x (u+b)) i
  rw [Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm, hab] at lower
  exact le_antisymm upper (by linarith [le_abs_self (x (u+a) i - x (u+b) i)])

end SupPeriods
