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

theorem rise_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (P : Set G) [DecidablePred (fun v => v ∈ P)] (d r : G) (endp : -(d+r) ∈ P)
    (z : G → ℝ) (lip : ∀ a b, z a - z b ≤ L (a-b))
    (w : z (-r) - z d = L (d+r)) (δ : ℝ) (pos : 0 < δ)
    (f : G → ℝ) (defn : ∀ v, f v = if v ∈ P then L v - δ else L v + δ) :
    Finset.univ.sup' Finset.univ_nonempty (fun u => z u - f (u-d)) = z d + δ := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro u _
    have hf : L (u - d) - δ ≤ f (u - d) := by
      rw [defn]
      split <;> linarith
    linarith [lip u d]
  · have he : -r - d = -(d + r) := by
      rw [sub_eq_add_neg, neg_add_rev]
    apply le_trans _ (Finset.le_sup' (fun u => z u - f (u-d)) (Finset.mem_univ (-r)))
    rw [he, defn, if_pos endp, symm]
    linarith

end SupPeriods
