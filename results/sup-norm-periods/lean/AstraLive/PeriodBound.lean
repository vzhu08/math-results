import AstraLive.Signs
import AstraLive.Countsigns
import AstraLive.Conclude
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

theorem period_full {n : ℕ} (D : Set (Fin n → ℝ)) (T : D → D)
    (hne : ∀ x y : D, dist (T x) (T y) ≤ dist x y) (x : D) :
    Function.minimalPeriod T x ≤ 2 ^ n := by
  refine conclude_full ?_ D T hne x
  intro G instG instF z hi hinv
  exact countsigns_full z hi hinv (signs_full z hi hinv)

end SupPeriods
