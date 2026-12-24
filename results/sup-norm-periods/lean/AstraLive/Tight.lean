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

theorem tight_full {G : Type} [AddCommGroup G] [Fintype G] (L s : G → ℝ) (δ η : ℝ) (hd : 0 < δ) (he : 5*δ < η)
    (hs : ∀ u, |s u| ≤ 1) (ht : ∀ u v, L (u-v) ≤ L u + L v)
    (gap : ∀ u v, L (u-v) < L u + L v → η ≤ L u + L v - L (u-v))
    (ok : ∀ u v, L (u-v) = L u + L v → 0 ≤ s u + s v)
    (partner : ∀ u, ∃ v, L (u-v) = L u + L v ∧ s u + s v = 0) :
    let f := fun u => L u + δ*s u
    (∀ u v, L (u-v) ≤ f u + f v) ∧ (∀ u, ∃ v, L (u-v) = f u + f v) := by
  dsimp only
  constructor
  · intro u v
    rcases (ht u v).eq_or_lt with h | h
    · have hnonneg := mul_nonneg hd.le (ok u v h)
      linarith only [h, hnonneg]
    · have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hs u)).1 hd.le
      have hv := mul_le_mul_of_nonneg_left (abs_le.mp (hs v)).1 hd.le
      have hg := gap u v h
      linarith only [hu, hv, hg, hd, he]
  · intro u
    obtain ⟨v, hL, hS⟩ := partner u
    refine ⟨v, ?_⟩
    have hz : δ * (s u + s v) = 0 := by rw [hS, mul_zero]
    linarith only [hL, hz]

end SupPeriods
