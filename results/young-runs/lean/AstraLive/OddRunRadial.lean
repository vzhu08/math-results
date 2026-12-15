import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace YoungRuns

private noncomputable def radialPrimitive (δ c u : ℝ) : ℝ :=
  u ^ 3 / (3 * c) - δ * u ^ 2 / (2 * c ^ 2) + δ ^ 2 * u / c ^ 3 -
    δ ^ 3 / c ^ 4 * Real.log (δ + c * u)

private theorem radialPrimitive_deriv {δ c u : ℝ} (hc : c ≠ 0) (hδu : δ + c * u ≠ 0) :
    HasDerivAt (radialPrimitive δ c) (u ^ 3 / (δ + c * u)) u := by
  have hid := hasDerivAt_id u
  have hl : HasDerivAt (fun v => δ + c * v) c u := by
    simpa using (hid.const_mul c).const_add δ
  have hlog := (Real.hasDerivAt_log hδu).comp u hl
  unfold radialPrimitive
  convert ((((hid.pow 3).div_const (3 * c)).sub
    (((hid.pow 2).const_mul δ).div_const (2 * c ^ 2))).add
      ((hid.const_mul (δ ^ 2)).div_const (c ^ 3))).sub
      (hlog.const_mul (δ ^ 3 / c ^ 4)) using 1
  · funext v
    simp [Pi.pow_apply, add_comm]
  · norm_num
    field_simp [hc, hδu]
    have huc : u * c + δ ≠ 0 := by simpa [mul_comm, add_comm] using hδu
    ring_nf
    field_simp [huc]
    ring

/-- The integral for the leading cubic logarithm in the reflected-wave expansion,
after the radial substitution `u = r²`. The radial Jacobian adds a factor `1/2`. -/
theorem leading_radial_log_integral {δ c b : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hb : 0 ≤ b) :
    (∫ u in (0 : ℝ)..b, u ^ 3 / (δ + c * u)) =
      b ^ 3 / (3 * c) - δ * b ^ 2 / (2 * c ^ 2) + δ ^ 2 * b / c ^ 3 -
        δ ^ 3 / c ^ 4 * Real.log (δ + c * b) + δ ^ 3 / c ^ 4 * Real.log δ := by
  have hpos (u : ℝ) (hu : u ∈ Set.uIcc 0 b) : 0 < δ + c * u := by
    rw [Set.uIcc_of_le hb] at hu
    exact add_pos_of_pos_of_nonneg hδ (mul_nonneg hc.le hu.1)
  have hcont : ContinuousOn (fun u => u ^ 3 / (δ + c * u)) (Set.uIcc 0 b) :=
    (continuousOn_id.pow 3).div (continuousOn_const.add
      (continuousOn_const.mul continuousOn_id)) fun u hu => (hpos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => radialPrimitive_deriv hc.ne' (hpos u hu).ne') hcont.intervalIntegrable]
  simp [radialPrimitive]

end YoungRuns
