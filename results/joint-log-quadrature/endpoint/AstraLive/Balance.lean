import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory

namespace LogMoment

-- Compare two powers using the exponential tangent at the first exponent.
private lemma tangent {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    q^a * ((b-a) * Real.log q + 1) ≤ q^b := by
  calc
    _ ≤ q^a * q^(b-a) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq.le a)
      rw [Real.rpow_def_of_pos hq, mul_comm]
      exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.rpow_add hq, add_sub_cancel]

private lemma chord {q p r : ℝ} (hq : 0 < q) (hp : 1 ≤ p) (hpr : p ≤ r) :
    (r-1)*q^p ≤ (r-p)*q + (p-1)*q^r := by
  have h := tangent hq p 1
  rw [Real.rpow_one] at h
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hpr),
    mul_le_mul_of_nonneg_left (tangent hq p r) (sub_nonneg.mpr hp)]

private lemma lower_tangent {q p r : ℝ} (hq : 0 < q) (hp : 1 ≤ p) (hr : 1 < r)
    (h : 0 ≤ (1+r)*q*Real.log q - q - q^r + 2) :
    (p-1)*(q + q^r - 2) ≤ (1+r)*(q^p-q) := by
  have ht := tangent hq 1 p
  rw [Real.rpow_one] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (by linarith only [hr] : 0 ≤ 1+r),
    mul_nonneg (sub_nonneg.mpr hp) h]

theorem balanced (r R : ℝ) (hr : 1 < r) (hR : 1 ≤ R)
    (hshape : 1 < R → ∀ q : ℝ, 0 < q → q ≤ R →
      0 ≤ (1+r)*q*Real.log q - q - q^r + 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) (hm : 0 < m)
    (hs : ∀ᵐ q ∂μ, m ≤ q ∧ q ≤ R * m)
    (hb : (∫ q, q ∂μ) + (∫ q, q ^ r ∂μ) = 2)
    (p : ℝ) (hp : 1 ≤ p) (hpr : p ≤ r) :
    (∫ q, q ∂μ) ≤ (∫ q, q ^ p ∂μ) ∧
      (∫ q, q ^ p ∂μ) ≤ (∫ q, q ^ r ∂μ) := by
  have hr0 := zero_lt_one.trans hr
  have integr (a : ℝ) (ha : 1 ≤ a) : Integrable (fun q => q^a) μ := by
    have h0 := zero_le_one.trans ha
    have meas := (Real.continuous_rpow_const h0).measurable
    apply (integrable_const ((R*m)^a)).mono' meas.aestronglyMeasurable
    refine hs.mono fun q hq => ?_
    have h := hm.le.trans hq.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h a)]
    exact Real.rpow_le_rpow h hq.2 h0
  have hi : Integrable (fun q => q) μ := by
    simpa only [Real.rpow_one] using integr 1 le_rfl
  have hir := integr r hr.le
  have hip := integr p hp
  have hmin : m ≤ 1 := by
    by_contra! h
    have h1 := integral_mono_ae (integrable_const m) hi (hs.mono fun _ hq => hq.1)
    have h2 := integral_mono_ae (integrable_const (m^r)) hir
      (hs.mono fun _ hq => Real.rpow_le_rpow hm.le hq.1 hr0.le)
    simp at h1 h2
    linarith only [h1, h2, hb, h, Real.one_lt_rpow h hr0]
  rcases hR.eq_or_lt with hR1 | hR1
  · have eq : ∀ᵐ q ∂μ, q = m := hs.mono fun q hq =>
      le_antisymm (by simpa only [← hR1, one_mul] using hq.2) hq.1
    have he : (∫ q, q ∂μ) = m :=
      (integral_congr_ae (g := fun _ => m) eq).trans (by simp)
    have he' (a : ℝ) : (∫ q, q^a ∂μ) = m^a :=
      (integral_congr_ae (g := fun _ => m^a)
        (eq.mono fun q hq => by rw [hq])).trans (by simp)
    have hm1 : m = 1 := by
      apply hmin.eq_or_lt.resolve_right
      intro h
      linarith only [hb, he, he' r, h, Real.rpow_lt_one hm.le h hr0]
    rw [he, he' p, he' r, hm1, Real.one_rpow, Real.one_rpow]
    exact ⟨le_rfl, le_rfl⟩
  have hmR : R*m ≤ R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmin (zero_le_one.trans hR)
  have hsum : Integrable (fun q => q + q^r) μ := hi.add hir
  have hdiff : Integrable (fun q => q + q^r - 2) μ := hsum.sub (integrable_const _)
  have hlow (a : ℝ) (ha : 1 ≤ a) : (∫ q, q ∂μ) ≤ (∫ q, q^a ∂μ) := by
    have hsub : Integrable (fun q => q^a - q) μ := (integr a ha).sub hi
    have h := integral_mono_ae (hdiff.const_mul (a-1)) (hsub.const_mul (1+r))
      (hs.mono fun q hq => lower_tangent (hm.trans_le hq.1) ha hr
        (hshape hR1 q (hm.trans_le hq.1) (hq.2.trans hmR)))
    rw [integral_const_mul, integral_const_mul, integral_sub hsum (integrable_const _),
      integral_add hi hir, hb, integral_sub (integr a ha) hi] at h
    simp only [integral_const, probReal_univ, one_smul, sub_self, mul_zero] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by linarith only [hr]))
  refine ⟨hlow p hp, ?_⟩
  have hu : Integrable (fun q => (r-p)*q + (p-1)*q^r) μ :=
    (hi.const_mul _).add (hir.const_mul _)
  have h := integral_mono_ae (hip.const_mul (r-1)) hu
    (hs.mono fun _ hq => chord (hm.trans_le hq.1) hp hpr)
  rw [integral_const_mul, integral_add (hi.const_mul _) (hir.const_mul _),
    integral_const_mul, integral_const_mul] at h
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hr)).mp
  linarith only [h, mul_le_mul_of_nonneg_left (hlow r hr.le) (sub_nonneg.mpr hpr)]

end LogMoment
