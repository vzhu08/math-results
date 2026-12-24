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

theorem drop_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (f : G → ℝ) (δ η : ℝ) (hd : 0 < δ) (he : 5*δ < η)
    (t : G) (ht : η ≤ L t) (fz : f 0 = δ) (ft : f t = L t - δ)
    (fn : f (-t) = L t - δ) (close : ∀ v, |f v - L v| ≤ δ)
    (gap : ∀ v, v ≠ 0 → v ≠ -t → η ≤ L t - |L (v+t) - L v|) :
    Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+t) - f v|) = L t - 2*δ := by
  have hz : |f (0 + t) - f 0| = L t - 2 * δ := by
    rw [zero_add, ft, fz, abs_of_nonneg (by linarith : 0 ≤ L t - δ - δ)]
    ring
  apply le_antisymm
  · apply Finset.sup'_le
    intro v hv
    change |f (v + t) - f v| ≤ L t - 2 * δ
    by_cases hv0 : v = 0
    · subst v
      exact hz.le
    by_cases hvn : v = -t
    · subst v
      rw [neg_add_cancel, fz, fn, abs_of_nonpos (by linarith : δ - (L t - δ) ≤ 0)]
      linarith
    have hg := gap v hv0 hvn
    have h₁ := le_abs_self (L (v + t) - L v)
    have h₂ := neg_le_abs (L (v + t) - L v)
    obtain ⟨ha, hb⟩ := abs_le.mp (close (v + t))
    obtain ⟨hc, hd'⟩ := abs_le.mp (close v)
    apply abs_le.mpr
    constructor <;> linarith
  · rw [← hz]
    exact Finset.le_sup' (fun v => |f (v + t) - f v|) (Finset.mem_univ (0 : G))

end SupPeriods
