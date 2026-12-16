import AstraLive.OddCompression
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.LinearCombination

/- The isometric substitution follows 1a. For odd runs we
retain a second difference in the denominator bound to obtain 1/12. -/
namespace YoungRuns
open scoped InnerProductSpace
noncomputable section

theorem oddCritical_eq : 1 - criticalH^2 = 2 * criticalH := by
  unfold criticalH
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem oddCritical_half : criticalH ≤ 1 / 2 := by
  nlinarith [oddCritical_eq]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (t : ℝ) (ht : 0 ≤ t) (hb : ‖b‖ = ‖a‖) (hc : ‖c‖ = ‖a‖)
    (hbc : ⟪b, c⟫_ℝ = ⟪a, b⟫_ℝ)
include ht hb hc hbc

theorem odd_gap_identity :
    ‖a + t • b - t^2 • c‖^2 - (1+t-t^2) * ⟪b, a + t • b - t^2 • c⟫_ℝ =
      (1-t^2) * (1-t-t^2) / 2 * ‖a-b‖^2 + t^2 * ‖a-c‖^2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (sq_nonneg t), inner_add_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, hc,
    real_inner_comm b a, hbc]
  ring

theorem odd_denominator_identity :
    ‖a + t • b - t^2 • c‖^2 + t^2 * ‖a+c‖^2 =
      ((1-t^2)^2 + 5*t^2 - 2*t*(1-t^2)) * ‖a‖^2 + t*(1-t^2)*‖a+b‖^2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (sq_nonneg t), inner_add_left, real_inner_smul_left,
    real_inner_smul_right, hb, hc, hbc]
  ring
omit ht in
theorem odd_surplus :
    ‖a+c‖^2 + 2 * ‖a+b‖^2 - ‖a‖^2 = 2 * ‖a‖^2 + ‖a+b+c‖^2 := by
  simp only [norm_add_sq_real, inner_add_left, hb, hc, hbc]
  ring
end

theorem oddRunWeight_mul_den {R : Type*} [NormedRing R] [CompleteSpace R]
    {T : R} (ht : ‖T‖ ≤ 1 / 2) : oddRunWeight T * oddRunDen T = T := by
  have hc : Commute T (oddRunDen T) :=
    ((Commute.one_right T).add_right (Commute.refl T)).sub_right
      ((Commute.refl T).mul_right (Commute.refl T))
  rw [oddRunWeight, mul_assoc, hc.eq, ← mul_assoc,
    Ring.inverse_mul_cancel _ (den_unit_closed ht), one_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V]

theorem isometric_gap (U : V →L[ℂ] V) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (u : V) :
    (1/12) * ‖u - U u‖^2 ≤ (1/3) * ‖u‖^2 -
      (⟪oddRunWeight ((criticalH : ℂ) • U) u, u⟫_ℂ).re := by
  let t := criticalH
  have ht : 0 ≤ t := criticalH_positive.le
  have he : 1-t^2 = 2*t := oddCritical_eq
  have ht' : t ≤ 1/2 := oddCritical_half
  let T := (t : ℂ) • U
  have hT : ‖T‖ ≤ t := by
    unfold T
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht (U.opNorm_le_bound zero_le_one (by simp [hU]))
  let D := oddRunDen T
  let v := Ring.inverse D u
  have hv : D v = u := by
    change (D * Ring.inverse D) u = u
    rw [Ring.mul_inverse_cancel _ (den_unit_closed (hT.trans ht'))]
    rfl
  have hd (w : V) : D w = w + (t : ℂ) • U w - ((t^2 : ℝ) : ℂ) • U (U w) := by
    simp only [D, oddRunDen, add_apply, sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, T, smul_apply,
      map_smul, smul_smul, Complex.ofReal_mul, sq]
  have hw : oddRunWeight T u = (t : ℂ) • U v := by
    rw [← hv, ← mul_apply_eq_comp, oddRunWeight_mul_den (hT.trans ht')]
    rfl
  have hdiff : u - U u = D (v - U v) := by
    rw [map_sub, ← hv, hd, hd]
    simp only [map_sub, map_add, map_smul]
  rw [hw, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  let _ := InnerProductSpace.rclikeToReal ℂ V
  have hbc (w : V) : ⟪U w, U (U w)⟫_ℝ = ⟪w, U w⟫_ℝ := by
    have h := congrArg (fun z : ℝ => z^2) (hU (w - U w))
    simp only [map_sub, norm_sub_sq_real, hU] at h
    linarith
  have hgap : ‖u‖^2 - 3*t*⟪U v, u⟫_ℝ =
      t^2 * ‖v - U v‖^2 + t^2 * ‖v - U (U v)‖^2 := by
    have h := odd_gap_identity v (U v) (U (U v)) t ht (hU _) ((hU _).trans (hU _)) (hbc _)
    rw [show 1+t-t^2 = 3*t by linarith, show 1-t-t^2 = t by linarith, he,
      show 2*t*t/2 = t^2 by ring] at h
    rw [← hv, hd, Complex.coe_smul, Complex.coe_smul]
    exact h
  let w := v - U v
  have hden := odd_denominator_identity w (U w) (U (U w)) t ht (hU _) ((hU _).trans (hU _)) (hbc _)
  have hsum : w + U w = v - U (U v) := by unfold w; rw [map_sub]; abel
  have hs := odd_surplus w (U w) (U (U w)) (hU _) ((hU _).trans (hU _)) (hbc _)
  rw [he, hsum] at hden
  rw [hsum] at hs
  have hsur := congrArg (fun z => t^2 * z) hs
  have hle : ‖u - U u‖^2 ≤ 4*t^2*‖w‖^2 + 4*t^2*‖v - U (U v)‖^2 := by
    rw [hdiff, hd, Complex.coe_smul, Complex.coe_smul]
    change ‖w + t • U w - t^2 • U (U w)‖^2 ≤ _
    linarith only [hden, hsur, mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖),
      mul_nonneg (sq_nonneg t) (sq_nonneg ‖v - U (U v) + U (U w)‖)]
  change 1/12 * _ ≤ 1/3 * _ - t * ⟪U v, u⟫_ℝ
  unfold w at hle
  linarith only [hgap, hle, mul_nonneg (sq_nonneg t) (sq_nonneg ‖v - U (U v)‖)]

end
end YoungRuns
