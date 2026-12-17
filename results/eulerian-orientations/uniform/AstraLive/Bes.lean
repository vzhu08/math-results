import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Real Set Filter
open scoped Interval Topology
namespace PortField

def angle (k : ℕ) (s : ℝ) := ∫ t in (0:ℝ)..π, cos t ^ k * exp (s*cos t)

private theorem ic (s : ℝ) (k : ℕ) :
    IntervalIntegrable (fun t => cos t ^ k * exp (s*cos t)) volume 0 π :=
  (show Continuous (fun t : ℝ => cos t ^ k * exp (s*cos t)) by fun_prop).intervalIntegrable _ _

theorem angle_deriv (k : ℕ) (s : ℝ) :
    HasDerivAt (angle k) (angle (k+1) s) s := by
  let F := fun (i : ℕ) (x t : ℝ) => cos t ^ i * exp (x*cos t)
  have cont (i x) : Continuous (F i x) := by unfold F; fun_prop
  have d (x t) : HasDerivAt (fun y => F k y t) (F (k+1) x t) x := by
    convert (((hasDerivAt_id' x).mul_const (cos t)).exp.const_mul (cos t ^ k)) using 1
    dsimp [F]
    ring
  have ub (x t) (h : x ∈ Metric.ball s 1) : ‖F (k+1) x t‖ ≤ exp (|s|+1) := by
    have hx : |x| ≤ |s|+1 := by
      rw [Metric.mem_ball,Real.dist_eq] at h
      linarith only [h,abs_sub_abs_le_abs_sub x s]
    have u : x * cos t ≤ |s|+1 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg x) (abs_cos_le_one t)).trans hx
    unfold F
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (exp_pos _).le
      (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))).trans (exp_le_exp.mpr u)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F k) (F' := F (k+1)) (bound := fun _ => exp (|s|+1))
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall (fun x => (cont k x).aestronglyMeasurable)) (ic s k)
    (cont _ _).aestronglyMeasurable
    (ae_of_all _ fun t _ x h => ub x t h) intervalIntegrable_const
    (ae_of_all _ fun t _ x _ => d x t)).2

private theorem angle_diff (s t : ℝ) :
    HasDerivAt (fun x => sin x * exp (s*cos x))
      (cos t*exp (s*cos t) + s*(cos t^2*exp (s*cos t))-s*(cos t^0*exp (s*cos t))) t := by
  convert (hasDerivAt_sin t).fun_mul (((hasDerivAt_cos t).const_mul s).exp) using 1
  linear_combination s*exp (s*cos t)*(sin_sq_add_cos_sq t)

theorem angle_eq (s : ℝ) : angle 1 s + s * angle 2 s = s * angle 0 s := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := π) (fun x _ => angle_diff s x)
    ((show Continuous (fun x => cos x*exp (s*cos x)+s*(cos x^2*exp (s*cos x))-
      s*(cos x^0*exp (s*cos x))) by fun_prop).intervalIntegrable _ _)
  have h : IntervalIntegrable (fun x => cos x*exp (s*cos x)) volume 0 π := by
    simpa using ic s 1
  rw [intervalIntegral.integral_sub (h.add ((ic s 2).const_mul s)) ((ic s 0).const_mul s),
    intervalIntegral.integral_add h ((ic s 2).const_mul s),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  simp only [sin_pi,sin_zero,zero_mul,sub_zero] at e
  simpa only [angle,pow_one] using sub_eq_zero.mp e

theorem angle_zero : angle 0 0 = π := by simp [angle]

theorem angle_pos (s : ℝ) : 0 < angle 0 s := by
  simp only [angle,pow_zero,one_mul]
  exact intervalIntegral.integral_pos pi_pos
    (show Continuous (fun t => exp (s*cos t)) by fun_prop).continuousOn
    (fun _ _ => (exp_pos _).le) ⟨0,⟨le_rfl,pi_pos.le⟩,exp_pos _⟩


end PortField
end
