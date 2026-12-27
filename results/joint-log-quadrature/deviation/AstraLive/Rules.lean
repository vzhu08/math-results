import AstraLive.Adjust
import AstraLive.Model

namespace LogMoment.Deviation

noncomputable def constantA : ℝ :=
  1.320323631693739147855624220029111556865246720569466826638896846

theorem A_holds : twinA.Holds constantA := by
  norm_num [Box.Holds, twinA, constantA, unit]

private lemma of_bounds {x l u : ℝ} (a b : ℤ) (hx : l ≤ x ∧ x ≤ u)
    (hlo : (a : ℝ) ≤ l * unit) (hhi : u * unit ≤ (b : ℝ)) :
    (Box.mk a b).Holds x :=
  ⟨hlo.trans (mul_le_mul_of_nonneg_right hx.1 Box.unit_pos.le),
    (mul_le_mul_of_nonneg_right hx.2 Box.unit_pos.le).trans hhi⟩

theorem two_holds : logTwo.Holds (Real.log 2) := by
  unfold logTwo
  refine of_bounds _ _ log_two_box ?_ ?_ <;> norm_num [unit]

private lemma ten_holds : logTen.Holds (Real.log 10) := by
  unfold logTen
  refine of_bounds _ _ log_ten_box ?_ ?_ <;> norm_num [unit]

private lemma shift_holds : shift.Holds 0.3863 := by
  norm_num [Box.Holds, shift, unit]

private lemma ordinary_holds : ordinary.Holds 0.75739 := by
  norm_num [Box.Holds, ordinary, unit]

private lemma zero_holds : (Box.exactInt 0).Holds 0 := by
  simpa using Box.int_holds 0

theorem decade_holds (i : ℕ) (hi : 4 ≤ i) (z : ℝ)
    (hz : (10:ℝ)^i ≤ z) (hz' : z ≤ (10:ℝ)^(i+1)) :
    9 ≤ Real.log z ∧ (decade i).inv.Holds (Real.log z + 0.3863)⁻¹ := by
  have hp : 0 < (10:ℝ)^i := by positivity
  have hlow := Real.log_le_log hp hz
  have hupp := Real.log_le_log (hp.trans_le hz) hz'
  rw [Real.log_pow] at hlow hupp
  have hni : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hni' : (0 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have hi' : (4 : ℝ) ≤ i := by exact_mod_cast hi
    linarith only [hi', hlow, mul_le_mul_of_nonneg_left log_ten_box.1 hni]
  · have hpos : 0 < (decade i).lo := by
      change 0 < (i : ℤ) * logTen.lo + shift.lo
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by positivity) (by decide +kernel)) (by decide +kernel)
    apply Box.Holds.inverse _ hpos
    unfold Box.Holds decade
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    constructor
    · have h := mul_le_mul_of_nonneg_left ten_holds.1 hni
      linarith only [h, mul_le_mul_of_nonneg_right hlow Box.unit_pos.le, shift_holds.1]
    · have h := mul_le_mul_of_nonneg_left ten_holds.2 hni'
      push_cast at h hupp
      linarith only [h, mul_le_mul_of_nonneg_right hupp Box.unit_pos.le, shift_holds.2]

theorem orig_models : Models orig (4.0156 / (Real.log 10)^2)
    (Real.log 1.469465 - 0.3863) 0 := by
  have hb : (Box.mk 401560000000000000 401560000000000000).Holds 4.0156 := by
    norm_num [Box.Holds, unit]
  have hl : (Box.mk 38489838896814000 38489838896815000).Holds (Real.log 1.469465) := by
    refine of_bounds _ _ log_orig_box ?_ ?_ <;> norm_num [unit]
  rw [div_eq_mul_inv, pow_two, sub_eq_add_neg]
  exact ⟨hb.times ((ten_holds.times ten_holds).inverse (by decide +kernel)),
    hl.plus shift_holds.negate, zero_holds⟩

theorem march_models : Models march 0.75739 (Real.log 1.465416 - 0.3863) 0 := by
  have hl : (Box.mk 38213916120466000 38213916120467000).Holds (Real.log 1.465416) := by
    refine of_bounds _ _ log_march_box ?_ ?_ <;> norm_num [unit]
  rw [sub_eq_add_neg]
  exact ⟨ordinary_holds, hl.plus shift_holds.negate, zero_holds⟩

theorem rev_models : Models rev 0.75739 (Real.log 1.470 - 0.3863) 0 := by
  have hl : (Box.mk 38526240079064000 38526240079065000).Holds (Real.log 1.470) := by
    refine of_bounds _ _ log_rev_box ?_ ?_ <;> norm_num [unit]
  rw [sub_eq_add_neg]
  exact ⟨ordinary_holds, hl.plus shift_holds.negate, zero_holds⟩

theorem short_models : Models short 0.75739 (0.384 - 0.3863) 0 := by
  have hl : (Box.mk 38400000000000000 38400000000000000).Holds 0.384 := by
    norm_num [Box.Holds, unit]
  rw [sub_eq_add_neg]
  exact ⟨ordinary_holds, hl.plus shift_holds.negate, zero_holds⟩

theorem corr_models : Models corr 0.75739 0 (-0.052) := by
  refine ⟨ordinary_holds, zero_holds, ?_⟩
  norm_num [Box.Holds, corr, unit]

end LogMoment.Deviation
