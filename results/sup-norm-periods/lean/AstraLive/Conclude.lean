import AstraLive.Reduction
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

theorem conclude_full {n : ℕ} (bound : ∀ (G : Type) [AddCommGroup G] [Fintype G] (z : G → Fin n → ℝ),
      Function.Injective z → (∀ g h t, dist (z (g+t)) (z (h+t)) = dist (z g) (z h)) →
      Fintype.card G ≤ 2^n)
    (D : Set (Fin n → ℝ)) (T : D → D)
    (hne : ∀ x y : D, dist (T x) (T y) ≤ dist x y) (x : D) :
    Function.minimalPeriod T x ≤ 2 ^ n := by
  apply reduction_full _ D T hne x
  intro p hp z hz hdist
  simpa only [ZMod.card] using bound (ZMod p) z hz hdist

end SupPeriods
