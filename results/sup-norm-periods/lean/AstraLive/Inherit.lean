import AstraLive.Persist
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

theorem inherit_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x y : G → Fin n → ℝ) (hi : Function.Injective x)
    (tx : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b))
    (ty : ∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b))
    (keep : ∀ a b, a ≠ b → ∀ i, x a i - x b i = dist (x a) (x b) →
      y a i - y b i = dist (y a) (y b)) :
    let L := fun a => dist (x a) (x 0)
    let M := fun a => dist (y a) (y 0)
    ∀ a b, L (a+b) = L a + L b → M (a+b) = M a + M b := by
  dsimp only
  intro a b h
  have hx : dist (x (a + b)) (x b) = dist (x a) (x 0) := by
    simpa only [zero_add] using tx a 0 b
  have hy : dist (y (a + b)) (y b) = dist (y a) (y 0) := by
    simpa only [zero_add] using ty a 0 b
  rw [← hy]
  apply persist_full x y hi keep (a + b) b 0
  rw [hx]
  exact h

end SupPeriods
