import AstraLive.YoungRuns1a.LocalModelDefinition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace YoungRuns1a

private noncomputable def radialPrimitive (δ c u : ℝ) : ℝ :=
  u ^ 3 / (3 * c) - δ * u ^ 2 / (2 * c ^ 2) +
    δ ^ 2 * u / c ^ 3 - δ ^ 3 * Real.log (δ + c * u) / c ^ 4

private theorem radialPrimitive_deriv {δ c u : ℝ} (hc : c ≠ 0) (hu : δ + c * u ≠ 0) :
    HasDerivAt (radialPrimitive δ c) (u ^ 3 / (δ + c * u)) u := by
  have hid := hasDerivAt_id u
  have h₁ := (hid.pow 3).div_const (3 * c)
  have h₂ := ((hid.pow 2).const_mul δ).div_const (2 * c ^ 2)
  have h₃ := (hid.const_mul (δ ^ 2)).div_const (c ^ 3)
  have hl := ((hid.const_mul c).const_add δ).log hu
  have h₄ := (hl.const_mul (δ ^ 3)).div_const (c ^ 4)
  convert (h₁.sub h₂ |>.add h₃ |>.sub h₄) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat]
    have he : u * c + δ ≠ 0 := by simpa only [add_comm, mul_comm] using hu
    field_simp [hc, hu, he]
    ring_nf
    field_simp [he]
    ring

/-- After the radial substitution `u = r²`, the leading order-six
angular numerator has this scalar integral. The coefficient multiplying
`δ³ log δ` is `1 / (2 * c^4)`. -/
theorem radial_log_integral {δ c b : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hb : 0 ≤ b) :
    (1 / 2 : ℝ) * (∫ u in 0..b, u ^ 3 / (δ + c * u)) =
      b ^ 3 / (6 * c) - δ * b ^ 2 / (4 * c ^ 2) + δ ^ 2 * b / (2 * c ^ 3) -
        δ ^ 3 * Real.log (δ + c * b) / (2 * c ^ 4) +
        δ ^ 3 * Real.log δ / (2 * c ^ 4) := by
  have hpos (x : ℝ) (hx : x ∈ Set.uIcc 0 b) : 0 < δ + c * x := by
    rw [Set.uIcc_of_le hb] at hx
    exact add_pos_of_pos_of_nonneg hδ (mul_nonneg hc.le hx.1)
  have hcont : ContinuousOn (fun u : ℝ => u ^ 3 / (δ + c * u)) (Set.uIcc 0 b) :=
    (continuous_id.pow 3).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun x hx => (hpos x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => radialPrimitive_deriv hc.ne' (hpos x hx).ne') hcont.intervalIntegrable]
  simp [radialPrimitive]
  ring

theorem criticalParameter_factor (t : ℝ) :
    criticalParameter t = (1 - 2 * t) * (1 + t) / (1 - t + t ^ 2) := by
  have h : 0 < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1/2)]
  unfold criticalParameter
  field_simp [h.ne']
  ring

/-- The critical point of the circle parameter is a simple zero. -/
theorem criticalParameter_at_half :
    criticalParameter (1 / 2) = 0 ∧ HasDerivAt criticalParameter (-4) (1 / 2) := by
  constructor
  · norm_num [criticalParameter]
  · let x := (1 / 2 : ℝ)
    have hi := hasDerivAt_id x
    have hn := hi.pow 2
    have hd := ((hasDerivAt_const x (1 : ℝ)).sub hi).add hn
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((hn.div hd (by norm_num [x])).const_mul 3)
    convert h using 1
    · rfl
    · norm_num [x]

end YoungRuns1a
