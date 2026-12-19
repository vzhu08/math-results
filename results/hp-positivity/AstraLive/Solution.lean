import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory
theorem AstraLive.bubble_transfer {S : Type} [MeasurableSpace S] (μ : Measure S)
    (K W : S → ℝ) (a b h L N : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hl : 0 < L)
    (hm : h / L ≤ 9 / 10) (hn : h * (1 - h / L) * min a b ≤ N)
    (hk : Integrable K μ) (hw : Integrable W μ)
    (hwmean : (∫ s, W s ∂μ) = 1 / max a b)
    (hend : ∀ᵐ s ∂μ, -(1 / 10 : ℝ) * W s ≤ K s) :
    0 ≤ N + h * (a*b) * (∫ s, K s ∂μ) := by
  have hK : (∫ s, -(1 / 10 : ℝ) * W s ∂μ) ≤ (∫ s, K s ∂μ) :=
    integral_mono_ae (hw.const_mul (-(1 / 10 : ℝ))) hk hend
  rw [integral_const_mul, hwmean] at hK
  have hcoef : (1 / 10 : ℝ) ≤ 1 - h / L := by
    linarith only [hm]
  have hN : h * (1 / 10) * min a b ≤ N := by
    exact le_trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef hh.le)
        (le_min ha.le hb.le)) hn
  have hprod : a * b * (1 / max a b) = min a b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]
      field_simp [hb.ne']
    · rw [max_eq_left hba, min_eq_right hba, mul_comm a b]
      field_simp [ha.ne']
  calc
    0 = h * (1 / 10) * min a b +
        h * (a * b) * (-(1 / 10 : ℝ) * (1 / max a b)) := by
          rw [← hprod]
          ring
    _ ≤ N + h * (a * b) * (∫ s, K s ∂μ) :=
      add_le_add hN (mul_le_mul_of_nonneg_left hK
        (mul_nonneg hh.le (mul_nonneg ha.le hb.le)))
