import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory

namespace LogMoment

private theorem pointwise {ρ t : ℝ} (hsmall : ρ ≤ 1 / 16) (ht : |t| ≤ ρ) :
    |(1+t)⁻¹ - (1 - t + t^2)| ≤ 16/15 * ρ * t^2 ∧
    |((1+t)⁻¹)^2 - (1 - 2*t + 3*t^2)| ≤ 9/2 * ρ * t^2 := by
  have ht' := (abs_le.mp ht).1
  have hpos : 0 < 1+t := by linarith only [ht', hsmall]
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans ht
  have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  constructor
  · have he : (1+t)⁻¹ - (1 - t + t^2) = -(t * t^2)/(1+t) := by
      field_simp
      ring
    have hc : 1 ≤ 16/15 * (1+t) := by linarith only [ht', hsmall]
    rw [he, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t),
      abs_of_pos hpos, div_le_iff₀ hpos]
    linarith only [hmul, mul_le_mul_of_nonneg_right hc (mul_nonneg hρ (sq_nonneg t))]
  · have he : ((1+t)⁻¹)^2 - (1 - 2*t + 3*t^2) =
        -(t * t^2 * (4+3*t))/(1+t)^2 := by
      field_simp
      ring
    have h4 : 0 ≤ 4+3*t := by linarith only [ht', hsmall]
    have hc : 4+3*t ≤ 9/2 * (1+t)^2 := by linarith only [ht', hsmall, sq_nonneg t]
    rw [he, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
      abs_of_nonneg h4, abs_of_nonneg (sq_nonneg (1+t)), div_le_iff₀ (pow_pos hpos 2)]
    linarith only [mul_le_mul hmul hc h4 (mul_nonneg hρ (sq_nonneg t))]

private theorem error_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ht : Integrable (fun t => t) μ) (hs : Integrable (fun t => t^2) μ)
    (hmean : (∫ t, t ∂μ) = 0)
    (f : ℝ → ℝ) (hf : Measurable f) (a b C : ℝ)
    (hbound : ∀ᵐ t ∂μ, |f t - (1 - a*t + b*t^2)| ≤ C * t^2) :
    |(∫ t, f t ∂μ) - (1 + b * (∫ t, t^2 ∂μ))| ≤ C * (∫ t, t^2 ∂μ) := by
  let P := fun t : ℝ => 1 - a*t + b*t^2
  have hlin : Integrable (fun t => 1 - a*t) μ := (integrable_const _).sub (ht.const_mul a)
  have hP : Integrable P μ := hlin.add (hs.const_mul b)
  have herr : Integrable (fun t => f t - P t) μ := by
    apply (hs.const_mul C).mono' (hf.aestronglyMeasurable.sub hP.aestronglyMeasurable)
    simpa only [P, Pi.sub_apply, Real.norm_eq_abs] using hbound
  have hfi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using herr.add hP
  have hp : (∫ t, P t ∂μ) = 1 + b * (∫ t, t^2 ∂μ) := by
    unfold P
    rw [integral_add hlin (hs.const_mul b),
      integral_sub (integrable_const _) (ht.const_mul a),
      integral_const_mul, integral_const_mul, hmean]
    simp
  rw [← hp, ← integral_sub hfi hP, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae herr.abs (hs.const_mul C) hbound)

theorem moment_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ : ℝ)
    (hsmall : ρ ≤ 1 / 16) (hsupp : ∀ᵐ t ∂μ, |t| ≤ ρ) (hmean : (∫ t, t ∂μ) = 0) :
    let s := ∫ t, t ^ 2 ∂μ
    0 ≤ s ∧ s ≤ ρ ^ 2 ∧
    |(∫ t, (1 + t)⁻¹ ∂μ) - (1 + s)| ≤ 16/15 * ρ * s ∧
    |(∫ t, ((1 + t)⁻¹)^2 ∂μ) - (1 + 3*s)| ≤ 9/2 * ρ * s := by
  have hsq : ∀ᵐ t ∂μ, t^2 ≤ ρ^2 :=
    hsupp.mono fun _ ht => sq_le_sq.mpr (ht.trans (le_abs_self ρ))
  have ht : Integrable (fun t => t) μ := by
    apply (integrable_const ρ).mono' measurable_id.aestronglyMeasurable
    simpa only [Real.norm_eq_abs, id_eq] using hsupp
  have hs : Integrable (fun t => t^2) μ := by
    apply (integrable_const (ρ^2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable
    exact hsq.mono fun t h => by simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg t)] using h
  have hf : Measurable (fun t : ℝ => (1 + t)⁻¹) := (measurable_const.add measurable_id).inv
  refine ⟨integral_nonneg (fun t => sq_nonneg t), ?_, ?_, ?_⟩
  · simpa using integral_mono_ae hs (integrable_const (ρ^2)) hsq
  · have hb := hsupp.mono fun _ h => (pointwise hsmall h).1
    simpa only [one_mul] using error_bound ht hs hmean _ hf 1 1 (16/15 * ρ)
      (by simpa only [one_mul] using hb)
  · exact error_bound ht hs hmean _ (hf.pow_const 2) 2 3 (9/2 * ρ)
      (hsupp.mono fun _ h => (pointwise hsmall h).2)

end LogMoment
