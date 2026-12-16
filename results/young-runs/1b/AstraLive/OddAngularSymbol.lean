import AstraLive.AngularSmooth
import AstraLive.OddIsometricGap
import AstraLive.OddRunSymbolProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Smooth extension of the actual odd-run angular symbol. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff ComplexConjugate

def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := Complex.norm_exp_ofReal_mul_I u
@[simp] theorem phase_re (u : ℝ) : (phase u).re = Real.cos u := Complex.exp_ofReal_mul_I_re u

theorem phase_neg (u : ℝ) : phase (-u) = conj (phase u) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp

@[fun_prop] theorem phase_smooth : ContDiff ℝ ∞ phase := by
  have he : phase = fun u : ℝ => (Real.cos u : ℂ) + (Real.sin u : ℂ)*Complex.I :=
    funext Complex.exp_ofReal_mul_I
  rw [he]
  fun_prop

theorem oddDen_re {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    2*(1/8) ≤ (oddDenominator z).re := by
  rw [oddDenominator, Complex.sub_re, Complex.add_re, Complex.one_re]
  have h := (Complex.re_le_norm (z*z)).trans (norm_mul_le z z)
  nlinarith [neg_le_abs z.re, Complex.abs_re_le_norm z, norm_nonneg z]

theorem oddDen_ne {z : ℂ} (hz : ‖z‖ ≤ 1/2) : oddDenominator z ≠ 0 := by
  intro he
  have h := oddDen_re hz
  rw [he, Complex.zero_re] at h
  norm_num at h

def smoothOdd (z : ℂ) := z * regularInverse (1/8) (oddDenominator z)

@[fun_prop] theorem smoothOdd_smooth : ContDiff ℝ ∞ smoothOdd := by
  have hi := smooth_regularInverse (k := 1/8) (by norm_num)
  unfold smoothOdd oddDenominator
  fun_prop

theorem smoothOdd_eq {z : ℂ} (hz : ‖z‖ ≤ 1/2) : smoothOdd z = oddSymbol z := by
  rw [smoothOdd, regularInverse_eq (by norm_num) (oddDen_re hz), oddSymbol, div_eq_mul_inv]

def signedH (p : ℝ × ℝ) :=
  -smoothOdd (((criticalH - p.1 : ℝ) : ℂ) * phase p.2)

theorem signedH_smooth : ContDiff ℝ ∞ signedH := by unfold signedH; fun_prop

theorem radiusH_le {s : ℝ} (hs : s ∈ Icc 0 criticalH) :
    ‖((criticalH-s : ℝ) : ℂ)‖ ≤ 1/2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (sub_le_self _ hs.1).trans oddCritical_half

theorem signedH_eq {s : ℝ} (hs : s ∈ Icc 0 criticalH) (u : ℝ) :
    signedH (s,u) = -oddSymbol (((criticalH - s : ℝ) : ℂ) * phase u) := by
  dsimp only [signedH]
  rw [smoothOdd_eq (by rw [norm_mul, phase_norm, mul_one]; exact radiusH_le hs)]

def slopeH (s : ℝ) : ℂ :=
  ((2+criticalH+(criticalH-s) : ℝ) : ℂ) *
    regularInverse (1/8) (oddDenominator ((criticalH-s : ℝ) : ℂ))

theorem slopeH_smooth : ContDiff ℝ ∞ slopeH := by
  have hi := smooth_regularInverse (k := 1/8) (by norm_num)
  unfold slopeH oddDenominator
  fun_prop

theorem oddConstant {s : ℝ} (hs : s ∈ Icc 0 criticalH) :
    1 + 3 * signedH (s,0) = (s : ℂ) * slopeH s := by
  have ho : 1-(criticalH : ℂ)^2 = 2*criticalH := by exact_mod_cast oddCritical_eq
  have hn := oddDen_ne (radiusH_le hs)
  rw [signedH_eq hs, phase_zero, mul_one, oddSymbol, slopeH,
    regularInverse_eq (by norm_num) (oddDen_re (radiusH_le hs))]
  field_simp
  unfold oddDenominator
  push_cast
  linear_combination ho

def angularSlopeH : ℝ := (2+criticalH+criticalH) / (3*criticalH)

theorem angularSlopeH_pos : 0 < angularSlopeH := by
  have := criticalH_positive
  unfold angularSlopeH
  positivity

theorem slopeH_zero : slopeH 0 = (angularSlopeH : ℂ) := by
  have hz : (0 : ℝ) ∈ Icc 0 criticalH := ⟨le_rfl, criticalH_positive.le⟩
  rw [slopeH, regularInverse_eq (by norm_num) (oddDen_re (radiusH_le hz))]
  have he : oddDenominator ((criticalH - 0 : ℝ) : ℂ) = ((3*criticalH : ℝ) : ℂ) := by
    rw [oddDenominator, sub_zero]
    have ho : 1-(criticalH : ℂ)^2 = 2*criticalH := by exact_mod_cast oddCritical_eq
    push_cast
    linear_combination ho
  rw [he, sub_zero, angularSlopeH, Complex.ofReal_div, div_eq_mul_inv]

end YoungRuns
