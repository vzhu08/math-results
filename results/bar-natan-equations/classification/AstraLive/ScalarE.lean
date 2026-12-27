import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

def E (z : ℝ) := if z = 0 then (1 : ℝ) else (exp z - 1) / z
def D (z : ℝ) := (E (-z))⁻¹

@[simp] lemma E0 : E 0 = 1 := by simp [E]

lemma Ep (z : ℝ) : 0 < E z := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [E, ite_eq_right h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
  · simp [h]
  · rw [E, ite_eq_right h.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h

lemma zE (z : ℝ) : z * E z = exp z - 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [E, ite_eq_right hz, mul_div_cancel₀ _ hz]

lemma negE (z : ℝ) : E (-z) = exp (-z) * E z := by
  by_cases hz : z = 0
  · simp [hz]
  have h := zE (-z)
  apply mul_left_cancel₀ hz
  rw [mul_left_comm, zE, mul_sub, ← exp_add, neg_add_cancel, exp_zero]
  linarith

lemma log_negE (z : ℝ) : log (E (-z)) = -z + log (E z) := by
  rw [negE, log_mul (exp_pos _).ne' (Ep _).ne', log_exp]

lemma addE (x y : ℝ) : x * E x + y * (exp x * E y) = (x+y) * E (x+y) := by
  rw [mul_left_comm y, zE, zE, zE, exp_add]
  ring

@[fun_prop] lemma anaE (z : ℝ) : AnalyticAt ℝ E z := by
  have h : E = dslope exp 0 := by
    ext w
    rcases eq_or_ne w 0 with rfl | hn
    · rw [dslope_same,Real.deriv_exp,E0,exp_zero]
    · rw [dslope_of_ne _ hn,slope_def_field,E,ite_eq_right hn,exp_zero,sub_zero]
  rw [h]
  exact analyticAt_rexp.dslope _

lemma derE (x : ℝ) : HasDerivAt E (deriv E x) x :=
  (anaE x).differentiableAt.hasDerivAt

lemma derE0 : deriv E 0 = 1/2 := by
  have h₁ := (derE (-0)).comp 0 (hasDerivAt_id' (0 : ℝ)).neg
  have h₂ := ((hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id' (0 : ℝ)).neg).mul (derE 0)
  have he : (fun z : ℝ => E (-z)) = fun z => exp (-z) * E z := funext negE
  change HasDerivAt (fun z => E (-z)) _ _ at h₁
  rw [he] at h₁
  have h := h₁.unique h₂
  simp only [neg_zero, exp_zero, E0, Function.comp_apply] at h
  norm_num at h
  linarith

lemma derEp (x : ℝ) : 0 < deriv E x := by
  by_cases hx : x = 0
  · rw [hx,derE0]
    norm_num
  have hh := (hasDerivAt_id' x).mul (derE x)
  change HasDerivAt (fun z => z * E z) _ x at hh
  rw [show (fun z : ℝ => z * E z) = fun z => exp z - 1 from funext zE] at hh
  have hh' := hh.unique ((hasDerivAt_exp x).sub_const 1)
  have h := mul_lt_mul_of_pos_right (add_one_lt_exp (neg_ne_zero.mpr hx)) (exp_pos x)
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  apply pos_of_mul_pos_right _ (sq_nonneg x)
  linear_combination h - x * hh' + zE x

lemma incE : StrictMono E := strictMono_of_deriv_pos derEp

lemma Dp (z : ℝ) : 0 < D z := inv_pos.mpr (Ep _)
lemma DE (z : ℝ) : D z * E (-z) = 1 := inv_mul_cancel₀ (Ep _).ne'
lemma D_rule (z : ℝ) : D z * (1 - exp (-z)) = z := by
  rw [show 1 - exp (-z) = z * E (-z) by linarith [zE (-z)],mul_left_comm,DE,mul_one]

@[fun_prop] lemma anaD (z : ℝ) : AnalyticAt ℝ D z := by
  exact ((anaE (-z)).comp (analyticAt_id.neg)).inv (Ep _).ne'

lemma derD (z : ℝ) : HasDerivAt D (deriv D z) z :=
  (anaD z).differentiableAt.hasDerivAt

lemma derDp (z : ℝ) : 0 < deriv D z := by
  have ha := ((derE (-z)).comp z (hasDerivAt_id' z).neg).inv (Ep _).ne'
  rw [(derD z).unique ha]
  simp only [Function.comp_apply, mul_neg, mul_one, neg_neg]
  exact div_pos (derEp _) (sq_pos_of_pos (Ep _))

lemma incD : StrictMono D := strictMono_of_deriv_pos derDp

lemma derD_rule (z : ℝ) :
    deriv D z * (1-exp (-z)) = 1 - D z * exp (-z) := by
  have h := (derD z).mul (((hasDerivAt_exp (-z)).comp z (hasDerivAt_id' z).neg).const_sub 1)
  change HasDerivAt (fun x => D x * (1-exp (-x))) _ z at h
  rw [show (fun x => D x * (1-exp (-x))) = (fun x => x) from funext D_rule] at h
  have he := h.unique (hasDerivAt_id' z)
  simp only [Function.comp_apply] at he
  linarith

end
end BarNatan.AnalyticPair
