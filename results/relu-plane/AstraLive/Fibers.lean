import AstraLive.Costs

/-! The two rays on a fixed first-coordinate fiber. -/
noncomputable section
namespace Plane
variable {M w v Y p e : ℝ}

lemma charge_bounds (hM : 0 ≤ M) (p : ℝ) :
    0 ≤ charge M p ∧ charge M p ≤ M+2 := by
  unfold charge
  constructor
  · exact add_nonneg (add_nonneg (ramp_nn _) (mul_nonneg hM (ramp_nn _))) (ramp_nn _)
  · linarith [ramp_le (1-p), mul_le_mul_of_nonneg_left (ramp_le (-p)) hM, ramp_le (p-2)]

lemma negative_contact (hM : 0 ≤ M) (hY : 0 < Y) :
    0 ≤ height M M 3 Y (-2*Y) := by
  rw [height, base, abs_of_nonpos (by linarith : -2*Y ≤ 0),
    max_eq_left (by linarith : 2*Y - -(-2*Y) ≤ 0), cap,
    min_eq_left (show 1 ≤ |-2*Y-1-3| by linarith [neg_le_abs (-2*Y-1-3)])]
  rw [charge, ramp_zero (by linarith : -2*Y-2 ≤ 0)]
  linarith [ramp_le (1 - -2*Y),mul_le_mul_of_nonneg_left (ramp_le (-(-2*Y))) hM]

lemma positive_contact (M : ℝ) (hY : 0 < Y) :
    height M 0 (ramp (Y-1)) Y Y = 0 := by
  rw [height,base,abs_of_pos hY,max_eq_right (by linarith : 0 ≤ 2*Y-Y),
    charge,ramp_zero (show -Y ≤ 0 by linarith)]
  rcases le_total Y 1 with h|h
  · rw [ramp_zero (by linarith : Y-1 ≤ 0), ramp_zero (by linarith : Y-2 ≤ 0),
      cap,sub_zero,abs_of_nonpos (by linarith : Y-1 ≤ 0),ramp,
      max_eq_right (by linarith : 0 ≤ 1-Y),neg_sub]
    ring
  rw [ramp_zero (show 1-Y ≤ 0 by linarith)]
  rcases le_total 2 Y with h2|h2
  · rw [ramp_one (show 1 ≤ Y-1 by linarith),cap,show Y-1-1 = Y-2 by ring,
      abs_of_nonneg (by linarith : 0 ≤ Y-2), ramp, max_eq_right (by linarith : 0 ≤ Y-2)]
    ring
  · rw [ramp_zero (show Y-2 ≤ 0 by linarith),ramp,max_eq_right (by linarith : 0 ≤ Y-1),
      min_eq_right (by linarith : Y-1 ≤ 1),cap,sub_self,abs_zero,min_eq_right zero_le_one]
    ring

lemma negative_bound (hw : w ≤ M) (hY : 1 ≤ Y) (hp : p ≤ -Y) :
    height M w v Y p ≤ 0 := by
  rw [height,charge,ramp_one (by linarith : 1 ≤ 1-p),ramp_one (by linarith : 1 ≤ -p),
    ramp_zero (by linarith : p-2 ≤ 0),base,abs_of_nonpos (by linarith : p ≤ 0)]
  linarith [cap_le (p-1-v), le_max_left 0 (2*Y - -p),le_max_right 0 (2*Y - -p)]

lemma positive_bound (hw : 0 ≤ w) (hY : 1 ≤ Y) (ht : Y+e ≤ 2)
    (hp : Y ≤ p) (h : height M w v Y p < e) :
    w < e ∧ p-Y < e ∧ cap (p-1-v) < e := by
  have hB : p-Y ≤ base p Y := by
    rw [base,abs_of_nonneg (by linarith : 0 ≤ p)]
    linarith [max_le (show 0 ≤ Y by linarith) (show 2*Y-p ≤ Y by linarith)]
  rw [height,charge,ramp_zero (by linarith : 1-p ≤ 0),ramp_zero (by linarith : -p ≤ 0)] at h
  have h2 : p ≤ 2 := by
    by_contra! h3
    have hh : ramp (p-2) ≤ p-2 := by
      rw [ramp,max_eq_right (show 0 ≤ p-2 by linarith)]
      exact min_le_right _ _
    linarith [cap_nn (p-1-v)]
  rw [ramp_zero (show p-2 ≤ 0 by linarith)] at h
  exact ⟨by linarith [cap_nn (p-1-v)],by linarith [cap_nn (p-1-v)],by linarith⟩

lemma endpoints (M w v Y t : ℝ) (hM : 0 ≤ M) (hw : 0 ≤ w ∧ w ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ 2*Y ≤ R ∧ height M w v Y (-R) ≤ t ∧ t ≤ height M w v Y R := by
  let R := |t| + 2*|Y| + M + 3
  have h0 : 0 ≤ R := by unfold R; positivity
  have ha : 2*Y ≤ R := by unfold R; linarith [le_abs_self Y,abs_nonneg t]
  refine ⟨R,h0,ha,?_,?_⟩
  · rw [height,base]
    have hr : |t| + 2*|Y| + M + 3 = R := rfl
    linarith [neg_le_abs t,le_abs_self Y,le_max_left 0 (2*Y-|-R|),
      cap_le (-R-1-v),(charge_bounds hM (-R)).1]
  · rw [height,base,abs_of_nonneg h0,max_eq_left (sub_nonpos.mpr ha)]
    have hr : |t| + 2*|Y| + M + 3 = R := rfl
    linarith [le_abs_self t,neg_le_abs Y,cap_nn (R-1-v),(charge_bounds hM R).2]

lemma height_cont (M w v Y : ℝ) : Continuous (height M w v Y) := by
  unfold height base charge ramp cap
  fun_prop

end Plane
