import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open MeasureTheory Set
noncomputable section
namespace AsymmetricFourier.BandAux

def band : Set ℝ := Icc (-(Real.pi / 2)) (Real.pi / 2)

def wave (y t : ℝ) := Complex.exp ((2 * (y : ℂ) * Complex.I) * t)

lemma wave_norm (y t : ℝ) : ‖wave y t‖ = 1 := by
  simp [wave, Complex.norm_exp]

lemma wave_cont (y : ℝ) : Continuous (wave y) := by
  unfold wave
  fun_prop

def amp (t : ℝ) := Real.cos t / 2

lemma amp_nonneg {t : ℝ} (h : t ∈ band) : 0 ≤ amp t := by
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc h) (by norm_num)

def kernel (y : ℝ) : ℂ := ∫ t in band, (amp t : ℂ) * wave y t

def antideriv (y t : ℝ) : ℂ :=
  ((Real.sin t : ℂ) + (2 * (y : ℂ) * Complex.I) * Real.cos t) * wave y t

lemma primitive (y t : ℝ) :
    HasDerivAt (antideriv y) ((2 * (1 - 4 * (y : ℂ)^2)) * ((amp t : ℂ) * wave y t)) t := by
  let z := 2 * (y : ℂ) * Complex.I
  have he : HasDerivAt (wave y) (wave y t * z) t := by
    have h := ((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp
    apply h.congr_deriv
    simp [wave, z]
  have h := ((Real.hasDerivAt_sin t).ofReal_comp.add
    ((Real.hasDerivAt_cos t).ofReal_comp.const_mul z)).mul he
  apply h.congr_deriv
  have hz : z^2 = -4*(y : ℂ)^2 := by
    unfold z
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  simp only [Pi.add_apply, amp, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination (Real.cos t : ℂ) * wave y t * hz

lemma identity (y : ℝ) :
    (2 * (1 - 4 * (y : ℂ)^2)) * kernel y =
    wave y (Real.pi / 2) + wave y (-(Real.pi / 2)) := by
  have hc : Continuous (fun t => (2 * (1 - 4 * (y : ℂ)^2)) * ((amp t : ℂ) * wave y t)) := by
    unfold amp wave
    fun_prop
  unfold kernel band
  rw [← integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := antideriv y)
      (fun t _ => primitive y t) (hc.intervalIntegrable _ _)]
  simp [antideriv, Real.sin_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma kernel_zero : kernel 0 = 1 := by
  have h := identity 0
  simp [wave] at h
  linear_combination h / 2

lemma kernel_bound (y : ℝ) : (4*y^2 - 1) * ‖kernel y‖ ≤ 1 := by
  have ha := congrArg norm (identity y)
  have hb := norm_add_le (wave y (Real.pi / 2)) (wave y (-(Real.pi / 2)))
  rw [← ha, norm_mul, norm_mul, Complex.norm_ofNat, wave_norm, wave_norm] at hb
  have he : (1 - 4 * (y : ℂ)^2) = (↑(1 - 4*y^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hb
  linarith [mul_le_mul_of_nonneg_right (neg_le_abs (1-4*y^2)) (norm_nonneg (kernel y))]

end AsymmetricFourier.BandAux
