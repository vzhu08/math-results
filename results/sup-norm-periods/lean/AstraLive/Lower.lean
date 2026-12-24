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

theorem lower_full {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
    (∀ d v, f (v+d) - f v ≤ M d) ∧ (∀ d, M (-d) = M d) := by
  intro M
  have h (d v : G) : |f (v + d) - f v| ≤ M d := by
    exact Finset.le_sup' (fun w => |f (w + d) - f w|) (Finset.mem_univ v)
  have hs (d : G) : M (-d) ≤ M d := by
    apply Finset.sup'_le
    intro v _
    rw [← sub_eq_add_neg, abs_sub_comm]
    simpa only [sub_add_cancel] using h d (v - d)
  constructor
  · intro d v
    exact (le_abs_self _).trans (h d v)
  · intro d
    exact le_antisymm (hs d) (by simpa only [neg_neg] using hs (-d))

end SupPeriods
