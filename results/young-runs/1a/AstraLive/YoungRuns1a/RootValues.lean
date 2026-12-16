import AstraLive.YoungRuns1a.TwoWalls
import Mathlib.Analysis.Real.Sqrt

namespace YoungRuns1a
noncomputable section

theorem pairEnergy_center : pairEnergy (1/2) 1 1 = 2/3 := by
  norm_num [pairEnergy, runKernel]

theorem reflectedSum_center : reflectedSum (1/2) 1 1 = -11/2 := by
  norm_num [reflectedSum, pairEnergy_center]

theorem rootDisc_center : rootDisc (1/2) 1 1 = 105/4 := by
  norm_num [rootDisc, reflectedSum_center]

private theorem sqrt_center : Complex.sqrt (105/4) = ↑(Real.sqrt 105 / 2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  have he : (105/4 : ℂ) = ((105/4 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Real.sqrt_div, h4]

theorem outer_center :
    outerRoot (1/2) 1 1 = (((-11 - Real.sqrt 105) / 4 : ℝ) : ℂ) := by
  rw [outerRoot, reflectedSum_center, rootDisc_center, sqrt_center]
  push_cast
  ring

theorem inner_center :
    innerRoot (1/2) 1 1 = (((-11 + Real.sqrt 105) / 4 : ℝ) : ℂ) := by
  rw [innerRoot, reflectedSum_center, rootDisc_center, sqrt_center]
  push_cast
  ring

theorem inner_small : ‖innerRoot (1/2) 1 1‖ < 1/4 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 105)
  have hp := Real.sqrt_nonneg 105
  rw [inner_center, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith

theorem outer_large : 4 < ‖outerRoot (1/2) 1 1‖ := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 105)
  have hp := Real.sqrt_nonneg 105
  rw [outer_center, Complex.norm_real, Real.norm_eq_abs]
  exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)

theorem outer_center_ne : outerRoot (1/2) 1 1 ≠ 0 :=
  norm_pos_iff.mp (by linarith [outer_large])

theorem den_real_ne (s : ℝ) : runDen (s : ℂ) ≠ 0 := by
  have hp : 0 < 1 - s + s*s := by nlinarith [sq_nonneg (s - 1/2)]
  rw [runDen, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

theorem den_outer_center : runDen (1/2 * outerRoot (1/2) 1 1) ≠ 0 := by
  rw [outer_center, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
  exact den_real_ne _

theorem scale_center : ampF (1/2) 1 1 ≠ 0 := by
  have h : outerRoot (1/2) 1 1 ≠ 1 := by
    intro he
    have := outer_large
    rw [he, norm_one] at this
    norm_num at this
  unfold ampF waveF waveD
  exact mul_ne_zero (div_ne_zero one_ne_zero (by norm_num [runDen])) (sub_ne_zero.mpr h.symm)

end
end YoungRuns1a
