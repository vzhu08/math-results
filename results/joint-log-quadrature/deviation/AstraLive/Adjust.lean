import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Set
namespace LogMoment.Deviation

noncomputable def adjust (y : ℝ) : ℝ :=
  y⁻¹ - (y^2)⁻¹ + Real.log y / y^3 - 1 / (4 * y * Real.sqrt y)

private noncomputable def gain (y : ℝ) :=
  2 / y + (1 - 3 * Real.log y) / y^2 + 3 / (8 * Real.sqrt y)

private noncomputable def dAdjust (y : ℝ) := (gain y - 1) / y^2

private lemma adjust_deriv (y : ℝ) (hy : 0 < y) : HasDerivAt adjust (dAdjust y) y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hid := hasDerivAt_id' y
  have hden : HasDerivAt (fun x : ℝ => 4 * x * Real.sqrt x) (6 * Real.sqrt y) y := by
    refine ((hid.const_mul 4).mul (Real.hasDerivAt_sqrt hy.ne')).congr_deriv ?_
    field_simp
    linarith only [Real.sq_sqrt hy.le]
  have h1 := hid.inv hy.ne'
  have h2 := (hid.pow 2).inv (show y^2 ≠ 0 by positivity)
  have h3 := (Real.hasDerivAt_log hy.ne').div (hid.pow 3) (show y^3 ≠ 0 by positivity)
  have h4 := (hasDerivAt_const y (1 : ℝ)).div hden (show 4*y*Real.sqrt y ≠ 0 by positivity)
  refine (((h1.sub h2).add h3).sub h4).congr_deriv ?_
  norm_num [dAdjust, gain]
  field_simp
  ring

private lemma gain_bounds (y : ℝ) (hy9 : 9 ≤ y) : 0 ≤ gain y ∧ gain y ≤ 1 := by
  have hy : 0 < y := by linarith only [hy9]
  have hs : 3 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by linarith only [hy9])
  have hsp : 0 < Real.sqrt y := by linarith only [hs]
  have hlog : Real.log y ≤ y / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < y / 2 by positivity)
    rw [Real.log_div hy.ne' (by norm_num)] at h
    linarith only [h, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  unfold gain
  constructor
  · have h : 0 ≤ 2 / y + (1 - 3 * Real.log y) / y^2 := by
      field_simp
      linarith only [hy, hlog]
    exact add_nonneg h (by positivity)
  · have h1 : 2 / y ≤ 1 / 4 := (div_le_iff₀ hy).mpr (by linarith only [hy9])
    have h2 : (1 - 3 * Real.log y) / y^2 ≤ 1/4 := by
      apply (div_le_iff₀ (sq_pos_of_pos hy)).mpr
      have hl := Real.log_nonneg (show 1 ≤ y by linarith only [hy9])
      linarith only [hl, hy9, sq_nonneg (y-9)]
    have h3 : 3 / (8 * Real.sqrt y) ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * Real.sqrt y)).mpr
      linarith only [hs]
    linarith only [h1, h2, h3]

theorem adjust_bound (L K : ℝ) (hL : 9 ≤ L) (hK : 0 < K) (hK' : K ≤ 0.7) :
    -0.8 ≤ (adjust (L + K) - adjust L) * (L+0.3863)^2 ∧
    (adjust (L + K) - adjust L) * (L+0.3863)^2 ≤ 0 := by
  have hl : 0 < L := by linarith only [hL]
  have hc : ContinuousOn adjust (Icc L (L+K)) :=
    fun y hy => (adjust_deriv y (hl.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, hd⟩ := exists_hasDerivAt_eq_slope adjust dAdjust (lt_add_of_pos_right L hK)
    hc (fun y hy => adjust_deriv y (hl.trans hy.1))
  rw [add_sub_cancel_left] at hd
  rw [← (eq_div_iff hK.ne').mp hd]
  have hy0 := hl.trans hy.1
  obtain ⟨hlo, hhi⟩ := gain_bounds y (hL.trans hy.1.le)
  have hlow : -1 / y^2 ≤ dAdjust y :=
    div_le_div_of_nonneg_right (by linarith only [hlo] : -1 ≤ gain y - 1) (sq_nonneg y)
  have hhigh : dAdjust y ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) (sq_nonneg y)
  constructor
  · calc
      _ ≤ (-1 / y^2) * K * (L+0.3863)^2 := by
        have hLy : L^2 ≤ y^2 := pow_le_pow_left₀ hl.le hy.1.le _
        have hKpow := mul_le_mul_of_nonneg_right hK' (sq_nonneg (L+0.3863))
        field_simp
        linarith only [hKpow, hLy, hL, sq_nonneg (L-9)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hK.le) (sq_nonneg _)
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hhigh hK.le)
      (sq_nonneg _)

/-- Rational bounds from the odd-power expansion of the logarithm. -/
private lemma enclose (x : ℝ) (n : ℕ) {v l u : ℝ} (he : (1+x)/(1-x) = v)
    (hx : 0 ≤ x) (hx' : x < 1)
    (h : let s := ∑ i ∈ range n, x ^ (2*i+1) / (2*i+1)
         l ≤ 2*s ∧ 2*(s + x^(2*n+1)/(1-x^2)) ≤ u) :
    l ≤ Real.log v ∧ Real.log v ≤ u := by
  have hlo := Real.sum_range_le_log_div hx hx' n
  have hhi := Real.log_div_le_sum_range_add hx hx' n
  rw [he] at hlo hhi
  exact ⟨by linarith only [h.1, hlo], by linarith only [h.2, hhi]⟩

theorem log_two_box : 0.69314718055994530 ≤ Real.log 2 ∧
    Real.log 2 ≤ 0.69314718055994532 := by
  refine enclose (1/3) 18 (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ]

theorem log_ten_box : 2.30258509299404 ≤ Real.log 10 ∧
    Real.log 10 ≤ 2.30258509299405 := by
  have h : 0.2231435513142097 ≤ Real.log 1.25 ∧ Real.log 1.25 ≤ 0.2231435513142098 := by
    refine enclose (1/9) 9 (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ]
  have he : Real.log 10 = 3 * Real.log 2 + Real.log 1.25 := by
    rw [show (10 : ℝ) = 2^3 * 1.25 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [he]
  exact ⟨by linarith only [log_two_box.1, h.1], by linarith only [log_two_box.2, h.2]⟩

theorem log_orig_box : 0.38489838896814 ≤ Real.log 1.469465 ∧
    Real.log 1.469465 ≤ 0.38489838896815 := by
  refine enclose (469465/2469465) 11 (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ]

theorem log_march_box : 0.38213916120466 ≤ Real.log 1.465416 ∧
    Real.log 1.465416 ≤ 0.38213916120467 := by
  refine enclose (465416/2465416) 11 (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ]

theorem log_rev_box : 0.38526240079064 ≤ Real.log 1.470 ∧
    Real.log 1.470 ≤ 0.38526240079065 := by
  refine enclose (47/247) 11 (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ]

end LogMoment.Deviation
