import AstraLive.OddTwoWalls
import AstraLive.OddAngularSymbol

/- H center calculations, using the root convention of 1a. -/
namespace YoungRuns
noncomputable section

theorem criticalH_ne : (criticalH : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr criticalH_positive.ne'

theorem criticalH_norm : ‖(criticalH : ℂ)‖ < 9/20 := by
  rw [Complex.norm_real, Real.norm_of_nonneg criticalH_positive.le]
  nlinarith [oddCritical_eq]

theorem den_center : oddRunDen ((criticalH : ℂ)*1) ≠ 0 := by
  rw [mul_one]
  exact (den_unit_closed (criticalH_norm.le.trans (by norm_num))).ne_zero

theorem pairEnergy_center : pairEnergy criticalH 1 1 = 2/3 := by
  have he : 1-(criticalH : ℂ)^2 = 2*criticalH := by exact_mod_cast oddCritical_eq
  have hz : oddDenominator ((criticalH : ℂ)*1) = 3*criticalH := by
    rw [oddDenominator, mul_one]
    linear_combination he
  unfold pairEnergy oddSymbol
  rw [hz, mul_one]
  have hn := criticalH_ne
  field_simp
  ring

theorem reflectedSum_center : reflectedSum criticalH 1 1 = -3 := by
  have he : (criticalH : ℂ)^2-1 = -(2*criticalH) := by
    have h : 1-(criticalH : ℂ)^2 = 2*criticalH := by exact_mod_cast oddCritical_eq
    linear_combination -h
  simp only [reflectedSum, pairEnergy_center, one_mul, he]
  have hn := criticalH_ne
  field_simp
  ring

theorem rootDisc_center : rootDisc criticalH 1 1 = 5 := by
  norm_num [rootDisc, reflectedSum_center]

private theorem sqrt_center : Complex.sqrt 5 = ↑(Real.sqrt 5) := by
  rw [Complex.sqrt_eq_real_add_ite]
  have he : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  norm_num

theorem outer_center :
    outerRoot criticalH 1 1 = (((-3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  rw [outerRoot, reflectedSum_center, rootDisc_center, sqrt_center]
  push_cast
  ring

theorem inner_center :
    innerRoot criticalH 1 1 = (((-3 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  rw [innerRoot, reflectedSum_center, rootDisc_center, sqrt_center]
  push_cast
  ring

theorem inner_small : ‖innerRoot criticalH 1 1‖ < 1/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  rw [inner_center, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith

theorem outer_large : 5/2 < ‖outerRoot criticalH 1 1‖ := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  rw [outer_center, Complex.norm_real, Real.norm_eq_abs]
  exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)

theorem outer_center_ne : outerRoot criticalH 1 1 ≠ 0 :=
  norm_pos_iff.mp (by linarith [outer_large])

theorem den_outer_center : oddRunDen (criticalH * outerRoot criticalH 1 1) ≠ 0 := by
  have h₁ : 2/5 < criticalH := by nlinarith [criticalH_positive, oddCritical_eq]
  have h₂ : Real.sqrt 5 > 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let z := criticalH * ((-3 - Real.sqrt 5)/2)
  have hz : z < -1 := by
    unfold z
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have hp : 1+z-z*z < 0 := by nlinarith [sq_nonneg z]
  rw [outer_center, ← Complex.ofReal_mul]
  change oddRunDen (z : ℂ) ≠ 0
  rw [oddRunDen, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr hp.ne

theorem scale_center : ampF criticalH 1 1 ≠ 0 := by
  have h : outerRoot criticalH 1 1 ≠ 1 := by
    intro he
    have := outer_large
    rw [he, norm_one] at this
    norm_num at this
  unfold ampF waveF waveD
  exact mul_ne_zero (div_ne_zero one_ne_zero den_center) (sub_ne_zero.mpr h.symm)

end
end YoungRuns
