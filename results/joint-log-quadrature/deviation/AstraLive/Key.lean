import AstraLive.Coefficients
import AstraLive.Adjust

namespace LogMoment.Deviation

noncomputable def keyValue (twin : Bool) (z : ℝ) :=
  if twin then
    ((∫ u in Set.Icc (1:ℝ) 2, ((Real.log z + Real.log u)⁻¹)^2) +
      (adjust (Real.log (2*z)) - adjust (Real.log z)) / z) * (Real.log z + 0.3863)^2
  else (∫ u in Set.Icc (1:ℝ) 2, (Real.log z + Real.log u)⁻¹) * (Real.log z + 0.3863)

private lemma truncation_box {x : ℝ} (h : |x| ≤ 0.000000004) :
    (Box.mk (-400000000) 400000000).Holds x := by
  norm_num [Box.Holds,unit]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

private lemma correction_box (i : ℕ) {z k : ℝ}
    (hz : (10:ℝ)^i ≤ z) (hk : -0.8 ≤ k ∧ k ≤ 0) :
    ((Box.mk (-80000000000000000) 0).mul (Box.exactInt ((10:ℤ)^i)).inv).Holds (k/z) := by
  have ht : 0 < (10:ℝ)^i := by positivity
  have hp := ht.trans_le hz
  have hlo : -0.8 ≤ (k/z)*(10:ℝ)^i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [hz,mul_le_mul_of_nonneg_right hk.1 ht.le]
  have hhi : (k/z)*(10:ℝ)^i ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hk.2 hp.le) ht.le
  have ha : (Box.mk (-80000000000000000) 0).Holds ((k/z)*(10:ℝ)^i) := by
    norm_num [Box.Holds,unit]
    constructor <;> linarith only [hlo,hhi]
  have hb : (Box.exactInt ((10:ℤ)^i)).Holds ((10:ℝ)^i) := by
    simpa only [Int.cast_pow,Int.cast_ofNat] using Box.int_holds ((10:ℤ)^i)
  have hb' : 0 < (Box.exactInt ((10:ℤ)^i)).lo := by
    unfold Box.exactInt unit
    dsimp only
    positivity
  have h := ha.times (hb.inverse hb')
  rwa [mul_assoc,mul_inv_cancel₀ ht.ne',mul_one] at h

private lemma correction (i : ℕ) {z : ℝ} (hz : (10:ℝ)^i ≤ z)
    (hL : 9 ≤ Real.log z) (h2 : Real.log 2 ≤ 0.7) :
    ((Box.mk (-80000000000000000) 0).mul (Box.exactInt ((10:ℤ)^i)).inv).Holds
      ((adjust (Real.log (2*z)) - adjust (Real.log z)) / z * (Real.log z + 0.3863)^2) := by
  have hp := (show 0 < (10:ℝ)^i by positivity).trans_le hz
  rw [div_mul_eq_mul_div]
  apply correction_box i hz
  rw [Real.log_mul (by norm_num) hp.ne',add_comm (Real.log 2)]
  exact adjust_bound _ _ hL (Real.log_pos (by norm_num)) h2

theorem key_approx (i : ℕ) (z : ℝ) (hz : (10:ℝ)^i ≤ z) (hL : 9 ≤ Real.log z)
    (twin : Bool) :
    ∃ e : ℝ, (remainder twin i).Holds e ∧
      keyValue twin z = series twin (Real.log z + 0.3863)⁻¹ + e := by
  have h2 : Real.log 2 ≤ 0.7 := by linarith only [log_two_box.2]
  let y := (Real.log z + 0.3863)⁻¹
  cases twin
  · have ht : |keyValue false z - series false y| ≤ 0.000000004 := by
      simpa only [keyValue,series,coeff,Bool.false_eq_true,ite_false] using
        estimate_one (Real.log z) hL h2
    refine ⟨_,truncation_box ht,?_⟩
    exact (add_sub_cancel _ _).symm
  · let M := (∫ u in Set.Icc (1:ℝ) 2, ((Real.log z + Real.log u)⁻¹)^2) *
        (Real.log z + 0.3863)^2
    have ht : |M - series true y| ≤ 0.000000004 := by
      simpa only [series,coeff,ite_true] using estimate_two (Real.log z) hL h2
    refine ⟨_,(truncation_box ht).plus (correction i hz hL h2),?_⟩
    simp only [keyValue,ite_true,add_mul]
    change M + _ = series true y + ((M - series true y) + _)
    ring

end LogMoment.Deviation
