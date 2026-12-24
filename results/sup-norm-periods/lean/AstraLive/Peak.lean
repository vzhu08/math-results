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

theorem peak_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (P : Set G) [DecidablePred (fun v => v ∈ P)] (hz : (0:G) ∉ P)
    (ind : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (d : G) (hd : d ∈ P) (z : G → ℝ) (lip : ∀ a b, z a - z b ≤ L (a-b))
    (w : z 0 - z d = L d) (δ η : ℝ) (pos : 0 < δ) (small : 5*δ < η)
    (gap : ∀ v, 0 < L v - (z v - z 0) → η ≤ L v - (z v - z 0))
    (f : G → ℝ) (defn : ∀ v, f v = if v ∈ P then L v - δ else L v + δ) :
    Finset.univ.sup' Finset.univ_nonempty (fun u => z u - f u) = z 0 - δ := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro u _
    change z u - f u ≤ z 0 - δ
    rw [defn u]
    by_cases hu : u ∈ P
    · rw [if_pos hu]
      have hs : 0 < L u - (z u - z 0) := by
        linarith only [lip u d, ind u hu d hd, w]
      linarith only [gap u hs, small, pos]
    · rw [if_neg hu]
      have hl := lip u 0
      rw [sub_zero] at hl
      linarith only [hl]
  · have hf : f 0 = δ := by
      rw [defn 0, if_neg hz, h0, zero_add]
    calc
      z 0 - δ = z 0 - f 0 := by rw [hf]
      _ ≤ _ := Finset.le_sup' (fun u => z u - f u) (Finset.mem_univ (0 : G))

end SupPeriods
