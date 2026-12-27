import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
noncomputable section
namespace LogMoment.Deviation

noncomputable def moment (j : ℕ) : ℝ :=
  ∫ u in Set.Icc (1 : ℝ) 2, (Real.log u - 0.3863)^j

private lemma log_cont : ContinuousOn Real.log (Icc (1:ℝ) 2) :=
  continuousOn_id.log fun _ h => (zero_lt_one.trans_le h.1).ne'

private lemma power_cont (j : ℕ) :
    ContinuousOn (fun u => (Real.log u - 0.3863)^j) (Icc (1:ℝ) 2) :=
  (log_cont.sub continuousOn_const).pow j

theorem moment_zero : moment 0 = 1 := by
  simp only [moment, pow_zero, setIntegral_const, Real.volume_real_Icc]
  norm_num

private lemma deriv_product (j : ℕ) (u : ℝ) (hu : u ∈ Icc (1:ℝ) 2) :
    HasDerivAt (fun x => x * (Real.log x - 0.3863)^(j+1))
      ((Real.log u - 0.3863)^(j+1) + (j+1:ℝ)*(Real.log u - 0.3863)^j) u := by
  have hn : u ≠ 0 := (zero_lt_one.trans_le hu.1).ne'
  have h := ((Real.hasDerivAt_log hn).sub_const 0.3863).fun_pow (j+1)
  convert (hasDerivAt_id' u).fun_mul h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, one_mul]
  field_simp

theorem moment_succ (j : ℕ) :
    moment (j+1) = 2 * (Real.log 2 - 0.3863)^(j+1) - (-0.3863:ℝ)^(j+1)
      - (j+1 : ℝ) * moment j := by
  have hlo : (1:ℝ) ≤ 2 := by norm_num
  have h₁ : IntervalIntegrable (fun u => (Real.log u - 0.3863)^(j+1)) volume 1 2 :=
    (power_cont _).intervalIntegrable_of_Icc hlo
  have h₂ : IntervalIntegrable (fun u => (j+1:ℝ)*(Real.log u - 0.3863)^j) volume 1 2 :=
    ((power_cont _).const_mul _).intervalIntegrable_of_Icc hlo
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => u * (Real.log u - 0.3863)^(j+1))
    (f' := fun u => (Real.log u - 0.3863)^(j+1) + (j+1:ℝ)*(Real.log u - 0.3863)^j)
    (a := 1) (b := 2) (by rw [uIcc_of_le hlo]; exact deriv_product j) (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul] at h
  simp only [intervalIntegral.integral_of_le hlo, ← integral_Icc_eq_integral_Ioc,
    Real.log_one,zero_sub,one_mul] at h
  exact eq_sub_of_add_eq h

private lemma expansions (x w : ℝ) (hw : (1-x)*w = 1) :
    (1-x) * (w - ∑ j ∈ Finset.range 7, x^j) = x^7 ∧
    (1-x)^2 * (w^2 - ∑ j ∈ Finset.range 7, (j+1:ℝ)*x^j) = x^7 * (8-7*x) := by
  constructor
  · rw [mul_sub,hw]
    norm_num [Finset.sum_range_succ]
    ring
  · rw [mul_sub,← mul_pow,hw]
    norm_num [Finset.sum_range_succ]
    ring

private lemma remainders (x w : ℝ) (hx : |x| ≤ 1/23) (hw : (1-x)*w = 1) :
    |w - ∑ j ∈ Finset.range 7, x^j| ≤ 0.000000004 ∧
    |w^2 - ∑ j ∈ Finset.range 7, (j+1:ℝ)*x^j| ≤ 0.000000004 := by
  have hpow : |x^7| ≤ (1/23:ℝ)^7 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hh : |8-7*x| ≤ 9 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have hl : 22/23 ≤ 1-x := by linarith only [(abs_le.mp hx).2]
  have hp : 0 ≤ 1-x := by linarith only [hl]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22/23) hl 2
  obtain ⟨h1,h2⟩ := expansions x w hw
  have he := congrArg abs h1
  have hf := congrArg abs h2
  rw [abs_mul,abs_of_nonneg hp] at he
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul] at hf
  have hprod := mul_le_mul hpow hh (abs_nonneg _) (by norm_num)
  constructor
  · have := mul_le_mul_of_nonneg_right hl
      (abs_nonneg (w - ∑ j ∈ Finset.range 7, x^j))
    linarith only [this,he,hpow]
  · have := mul_le_mul_of_nonneg_right hs
      (abs_nonneg (w^2 - ∑ j ∈ Finset.range 7, (j+1:ℝ)*x^j))
    linarith only [this,hf,hprod]

private def series (a : ℕ → ℝ) (y u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, a j * ((Real.log u - 0.3863)*(-y))^j

private lemma term_cont (a : ℕ → ℝ) (y : ℝ) (j : ℕ) :
    ContinuousOn (fun u => a j * ((Real.log u - 0.3863)*(-y))^j) (Icc (1:ℝ) 2) :=
  (((log_cont.sub continuousOn_const).mul_const (-y)).pow j).const_mul (a j)

private lemma integral_series (a : ℕ → ℝ) (y : ℝ) :
    (∫ u in Icc (1:ℝ) 2, series a y u) =
      ∑ j ∈ Finset.range 7, a j * moment j * (-y)^j := by
  unfold series
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    simp only [mul_pow]
    rw [integral_mul_const,mul_assoc]
    rfl
  · intro i _
    exact (term_cont a y i).integrableOn_Icc

private lemma integrate_error (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (1:ℝ) 2))
    (m y : ℝ) (a : ℕ → ℝ)
    (he : ∀ u ∈ Icc (1:ℝ) 2, |f u * m - series a y u| ≤ 0.000000004) :
    |(∫ u in Icc (1:ℝ) 2, f u) * m -
      ∑ j ∈ Finset.range 7, a j * moment j * (-y)^j| ≤ 0.000000004 := by
  have hc : ContinuousOn (series a y) (Icc (1:ℝ) 2) :=
    continuousOn_finsetSum _ (fun i _ => term_cont a y i)
  have hf' : IntegrableOn (fun u => f u * m) (Icc (1:ℝ) 2) volume :=
    (hf.mul_const m).integrableOn_Icc
  have hc' : IntegrableOn (series a y) (Icc (1:ℝ) 2) volume := hc.integrableOn_Icc
  rw [← integral_series,← integral_mul_const,← integral_sub hf' hc']
  have hvol : volume.real (Icc (1:ℝ) 2) = 1 := by rw [Real.volume_real_Icc]; norm_num
  have h := norm_setIntegral_le_of_norm_le_const
    (f := fun u => f u * m - series a y u) (C := 0.000000004)
    (show volume (Icc (1:ℝ) 2) < ⊤ from isCompact_Icc.measure_lt_top)
    (fun u hu => by rw [Real.norm_eq_abs]; exact he u hu)
  rwa [Real.norm_eq_abs,hvol,mul_one] at h

private lemma integrand_cont (L : ℝ) (hL : 9 ≤ L) :
    ContinuousOn (fun u => (L+Real.log u)⁻¹) (Icc (1:ℝ) 2) := by
  apply (continuousOn_const.add log_cont).inv₀
  intro u hu
  exact (show 0 < L+Real.log u by linarith only [hL,Real.log_nonneg hu.1]).ne'

private lemma normalize (L : ℝ) (hL : 9 ≤ L) (h2 : Real.log 2 ≤ 0.7)
    (u : ℝ) (hu : u ∈ Icc (1:ℝ) 2) :
    let x := (Real.log u - 0.3863)*(-(L+0.3863)⁻¹)
    let w := (L+Real.log u)⁻¹ * (L+0.3863)
    |x| ≤ 1/23 ∧ (1-x)*w = 1 := by
  have hlo := Real.log_nonneg hu.1
  have hhi := (Real.log_le_log (zero_lt_one.trans_le hu.1) hu.2).trans h2
  have hd : 0 < L+0.3863 := by linarith only [hL]
  have hp : 0 < L+Real.log u := by linarith only [hL,hlo]
  constructor
  · rw [abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hd),← div_eq_mul_inv,div_le_iff₀ hd,abs_le]
    constructor <;> linarith only [hL,hlo,hhi]
  · field_simp
    ring

theorem estimate_one (L : ℝ) (hL : 9 ≤ L) (h2 : Real.log 2 ≤ 0.7) :
    let y := (L + 0.3863)⁻¹
    |(∫ u in Set.Icc (1 : ℝ) 2, (L + Real.log u)⁻¹) * (L + 0.3863)
      - ∑ j ∈ Finset.range 7, moment j * (-y)^j| ≤ 0.000000004 := by
  intro y
  have h := integrate_error _ (integrand_cont L hL) (L+0.3863) y (fun _ => 1) (by
    intro u hu
    obtain ⟨hx,hw⟩ := normalize L hL h2 u hu
    simpa only [series,one_mul] using (remainders _ _ hx hw).1)
  simpa only [one_mul] using h

theorem estimate_two (L : ℝ) (hL : 9 ≤ L) (h2 : Real.log 2 ≤ 0.7) :
    let y := (L + 0.3863)⁻¹
    |(∫ u in Set.Icc (1 : ℝ) 2, ((L + Real.log u)⁻¹)^2) * (L + 0.3863)^2
      - ∑ j ∈ Finset.range 7, (j+1:ℝ) * moment j * (-y)^j| ≤ 0.000000004 := by
  intro y
  have hf : ContinuousOn (fun u => ((L+Real.log u)⁻¹)^2) (Icc (1:ℝ) 2) := by
    simp only [sq]
    exact (integrand_cont L hL).mul (integrand_cont L hL)
  refine integrate_error _ hf ((L+0.3863)^2) y (fun j => (j+1:ℝ)) ?_
  intro u hu
  obtain ⟨hx,hw⟩ := normalize L hL h2 u hu
  rw [← mul_pow]
  exact (remainders _ _ hx hw).2

end LogMoment.Deviation
end
