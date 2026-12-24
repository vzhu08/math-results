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

theorem ends_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b)) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c)
    (u g h v : G) (ug : u ≠ g) (gh : g ≠ h) (hv : h ≠ v) (i : Fin n)
    (one : x g i - x u i = dist (x g) (x u))
    (two : x h i - x g i = dist (x h) (x g))
    (three : x v i - x h i = dist (x v) (x h)) : False := by
  have hs := short (v - h) (h - g) (g - u)
    (sub_ne_zero.mpr hv.symm) (sub_ne_zero.mpr gh.symm) (sub_ne_zero.mpr ug.symm)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at hs
  have hd := dist_le_pi_dist (x v) (x u) i
  rw [Real.dist_eq, metric] at hd
  rw [metric] at one two three
  linarith [le_abs_self (x v i - x u i)]

end SupPeriods
