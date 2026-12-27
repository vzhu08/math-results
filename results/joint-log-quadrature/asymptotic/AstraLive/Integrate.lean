import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory

namespace LogMoment

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ : ℝ}

theorem square_bounds (hsupp : ∀ᵐ z ∂μ, |z| ≤ ρ) :
    Integrable (fun z => z) μ ∧ Integrable (fun z => z^2) μ ∧
    0 ≤ (∫ z, z^2 ∂μ) ∧ (∫ z, z^2 ∂μ) ≤ ρ^2 := by
  have hsq : ∀ᵐ z ∂μ, z^2 ≤ ρ^2 :=
    hsupp.mono fun _ h => sq_le_sq.mpr (h.trans (le_abs_self ρ))
  have hi : Integrable (fun z => z) μ := by
    apply (integrable_const ρ).mono' measurable_id.aestronglyMeasurable
    simpa only [Real.norm_eq_abs, id_eq] using hsupp
  have hs : Integrable (fun z => z^2) μ := by
    apply (integrable_const (ρ^2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable
    exact hsq.mono fun z h => by
      simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg z)] using h
  refine ⟨hi, hs, integral_nonneg (fun z => sq_nonneg z), ?_⟩
  simpa using integral_mono_ae hs (integrable_const (ρ^2)) hsq

theorem expand_integral (hρ : ρ ≤ 1/2) (hsupp : ∀ᵐ z ∂μ, |z| ≤ ρ)
    (hmean : (∫ z, z ∂μ) = 0) {p D : ℝ} (hp : 0 < p) (hD : 0 < D)
    (ht : ∀ z : ℝ, |z| ≤ 1/2 →
      |(1+z)^(-p) - (1 + -p*z + (-p*(-p-1)/2)*z^2)| ≤ D * |z| * z^2) :
    let s := ∫ z, z^2 ∂μ
    let A := ∫ z, ((1+z)^p)⁻¹ ∂μ
    |A - (1 + (p*(p+1)/2)*s)| ≤ D * ρ * s := by
  obtain ⟨hi, hs, _, _⟩ := square_bounds hsupp
  let f := fun z : ℝ => ((1+z)^p)⁻¹
  let B := p*(p+1)/2
  let P := fun z : ℝ => 1 + -p*z + B*z^2
  have hf : Measurable f :=
    ((Real.continuous_rpow_const hp.le).measurable.comp
      (measurable_const.add measurable_id)).inv
  have hlin : Integrable (fun z => 1 + -p*z) μ :=
    (integrable_const _).add (hi.const_mul _)
  have hP : Integrable P μ := hlin.add (hs.const_mul B)
  have hbound : ∀ᵐ z ∂μ, |f z - P z| ≤ D*ρ*z^2 := by
    refine hsupp.mono fun z hz => ?_
    have h := ht z (hz.trans hρ)
    have hz' : 0 ≤ 1+z := by linarith only [(abs_le.mp hz).1, hρ]
    rw [Real.rpow_neg hz', show -p*(-p-1)/2 = B by dsimp [B]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hD.le)
      (sq_nonneg z))
  have herr : Integrable (fun z => f z - P z) μ := by
    apply (hs.const_mul (D*ρ)).mono' (hf.aestronglyMeasurable.sub hP.aestronglyMeasurable)
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hbound
  have hfi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using herr.add hP
  have hpoly : (∫ z, P z ∂μ) = 1 + B * (∫ z, z^2 ∂μ) := by
    unfold P
    rw [integral_add hlin (hs.const_mul B), integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul, integral_const_mul, hmean]
    simp
  change |(∫ z, f z ∂μ) - (1 + B*(∫ z, z^2 ∂μ))| ≤ D*ρ*(∫ z, z^2 ∂μ)
  rw [← hpoly, ← integral_sub hfi hP, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae herr.abs (hs.const_mul (D*ρ)) hbound)

omit [IsProbabilityMeasure μ] in
theorem scale_integral (hρ : ρ ≤ 1/2) (hsupp : ∀ᵐ z ∂μ, |z| ≤ ρ)
    {y : ℝ} (hy : 0 < y) (p : ℝ) :
    (∫ z, (y / (1+z))^p ∂μ) = y^p * (∫ z, ((1+z)^p)⁻¹ ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine hsupp.mono fun z hz => ?_
  have hz' : 0 ≤ 1+z := by linarith only [(abs_le.mp hz).1, hρ]
  dsimp only
  rw [Real.div_rpow hy.le hz', div_eq_mul_inv]

omit [IsProbabilityMeasure μ] in
theorem scale_mono (hρ : ρ ≤ 1/2) (hsupp : ∀ᵐ z ∂μ, |z| ≤ ρ)
    {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hxy : x ≤ y) :
    (∫ z, (x / (1+z))^p ∂μ) ≤ (∫ z, (y / (1+z))^p ∂μ) := by
  rw [scale_integral hρ hsupp hx, scale_integral hρ hsupp (hx.trans_le hxy)]
  apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxy hp.le)
  apply integral_nonneg_of_ae
  refine hsupp.mono fun z hz => ?_
  exact inv_nonneg.mpr (Real.rpow_nonneg (by linarith only [(abs_le.mp hz).1, hρ]) p)

end LogMoment
