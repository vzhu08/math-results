import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! A smooth extension of complex inversion from a closed right half-plane. -/
noncomputable section
namespace YoungRuns
open scoped ContDiff

def shiftedRe (k x : ℝ) :=
  (1 - Real.smoothTransition ((x-k)/k))*k + Real.smoothTransition ((x-k)/k)*x

theorem shiftedRe_pos {k : ℝ} (hk : 0 < k) (x : ℝ) : 0 < shiftedRe k x := by
  unfold shiftedRe
  by_cases hx : x ≤ k
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hk.le)]
    simpa using hk
  · have h := mul_nonneg (Real.smoothTransition.nonneg ((x-k)/k))
      (sub_nonneg.mpr (le_of_not_ge hx))
    linarith

theorem shiftedRe_eq {k x : ℝ} (hk : 0 < k) (hx : 2*k ≤ x) : shiftedRe k x = x := by
  unfold shiftedRe
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hk).mpr (by linarith))]
  simp

def regularInverse (k : ℝ) (z : ℂ) :=
  (z + ((shiftedRe k z.re - z.re : ℝ) : ℂ))⁻¹

theorem regularInverse_eq {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : 2*k ≤ z.re) :
    regularInverse k z = z⁻¹ := by simp [regularInverse, shiftedRe_eq hk hz]

theorem smooth_regularInverse {k : ℝ} (hk : 0 < k) : ContDiff ℝ ∞ (regularInverse k) := by
  have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have ht : ContDiff ℝ ∞ (fun z : ℂ => Real.smoothTransition ((z.re-k)/k)) :=
    Real.smoothTransition.contDiff.comp ((hr.sub contDiff_const).div_const k)
  have hs : ContDiff ℝ ∞ (fun z : ℂ => shiftedRe k z.re) :=
    ((contDiff_const.sub ht).mul contDiff_const).add (ht.mul hr)
  have hc : ContDiff ℝ ∞ (fun z : ℂ => z + ((shiftedRe k z.re - z.re : ℝ) : ℂ)) :=
    contDiff_id.add (Complex.ofRealCLM.contDiff.comp (hs.sub hr))
  apply hc.inv
  intro z he
  have hh := congrArg Complex.re he
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh
  linarith [shiftedRe_pos hk z.re]

end YoungRuns
