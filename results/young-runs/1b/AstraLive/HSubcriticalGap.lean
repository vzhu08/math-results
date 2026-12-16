import AstraLive.OddIsometricGap

/-! Energy control on the positive side of the critical point.
The slack from 12 to 14 still allows both exact H corner tests. -/
noncomputable section
namespace YoungRuns
open Filter Set Topology
open scoped InnerProductSpace

namespace HGap

def A (t : ℝ) := (1-t^2)*(1-t-t^2)/2
def C (t : ℝ) := (1-t^2)^2+5*t^2-2*t*(1-t^2)
def D (t : ℝ) := 1+t-t^2

def Good (t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1/2 ∧ 3*t ≤ D t ∧
  D t * (C t-3*t^2) < 14*t*A t ∧
  D t * (t*(1-t^2)+2*t^2) < 14*t*t^2

theorem near : ∀ᶠ s in 𝓝[>] (0:ℝ), Good (criticalH - s) := by
  have f : Continuous (fun t => D t * (C t-3*t^2) - 14*t*A t) := by unfold A C D; fun_prop
  have g : Continuous (fun t => D t * (t*(1-t^2)+2*t^2) - 14*t*t^2) := by unfold D; fun_prop
  have ha : A criticalH = criticalH^2 := by
    rw [A,oddCritical_eq,show 1-criticalH-criticalH^2 = criticalH by linarith [oddCritical_eq]]
    ring
  have hc : C criticalH = 5*criticalH^2 := by rw [C,oddCritical_eq]; ring
  have hd : D criticalH = 3*criticalH := by unfold D; linarith [oddCritical_eq]
  have hp := criticalH_positive
  have hf : D criticalH * (C criticalH-3*criticalH^2) - 14*criticalH*A criticalH < 0 := by
    rw [ha,hc,hd]
    linarith [show 0 < criticalH^3 by positivity]
  have hg : D criticalH * (criticalH*(1-criticalH^2)+2*criticalH^2) -
      14*criticalH*criticalH^2 < 0 := by
    rw [hd,oddCritical_eq]
    linarith [show 0 < criticalH^3 by positivity]
  have h : Tendsto (fun s : ℝ => criticalH-s) (𝓝[>] 0) (𝓝 criticalH) := by
    simpa using (tendsto_const_nhds (x := criticalH)).sub
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT hp,((f.tendsto _).comp h).eventually (gt_mem_nhds hf),
    ((g.tendsto _).comp h).eventually (gt_mem_nhds hg)] with s hs ha hc
  refine ⟨sub_pos.mpr hs.2,(sub_le_self _ hs.1.le).trans oddCritical_half,?_,
    sub_neg.mp ha,sub_neg.mp hc⟩
  unfold D
  nlinarith [oddCritical_eq,hs.1,hs.2]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem estimate {t : ℝ} (h : Good t) (U : V →L[ℂ] V) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (u : V) :
    (1/14) * ‖u - U u‖^2 ≤ (1/3) * ‖u‖^2 -
      (⟪oddRunWeight ((t : ℂ) • U) u, u⟫_ℂ).re := by
  obtain ⟨hp,ht',hpos,ha,hb⟩ := h
  have ht := hp.le
  let T := (t : ℂ) • U
  have hT : ‖T‖ ≤ t := by
    unfold T
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht (U.opNorm_le_bound zero_le_one (by simp [hU]))
  let R := oddRunDen T
  let v := Ring.inverse R u
  have hv : R v = u := by
    change (R * Ring.inverse R) u = u
    rw [Ring.mul_inverse_cancel _ (den_unit_closed (hT.trans ht'))]
    rfl
  have hd (w : V) : R w = w + (t : ℂ) • U w - ((t^2 : ℝ) : ℂ) • U (U w) := by
    simp only [R, oddRunDen, add_apply, sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, T, smul_apply,
      map_smul, smul_smul, Complex.ofReal_mul, sq]
  have hw : oddRunWeight T u = (t : ℂ) • U v := by
    rw [← hv, ← mul_apply_eq_comp, oddRunWeight_mul_den (hT.trans ht')]
    rfl
  have hdiff : u - U u = R (v - U v) := by
    rw [map_sub, ← hv, hd, hd]
    simp only [map_sub, map_add, map_smul]
  rw [hw, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  let _ := InnerProductSpace.rclikeToReal ℂ V
  have hbc (w : V) : ⟪U w, U (U w)⟫_ℝ = ⟪w, U w⟫_ℝ := by
    have h := congrArg (fun z : ℝ => z^2) (hU (w - U w))
    simp only [map_sub, norm_sub_sq_real, hU] at h
    linarith
  have hgap : ‖u‖^2 - D t * ⟪U v, u⟫_ℝ =
      A t * ‖v - U v‖^2 + t^2 * ‖v - U (U v)‖^2 := by
    rw [← hv, hd, Complex.coe_smul, Complex.coe_smul]
    exact odd_gap_identity v (U v) (U (U v)) t ht (hU _) ((hU _).trans (hU _)) (hbc _)
  let w := v - U v
  have hden := odd_denominator_identity w (U w) (U (U w)) t ht (hU _) ((hU _).trans (hU _)) (hbc _)
  have hsum : w + U w = v - U (U v) := by unfold w; rw [map_sub]; abel
  have hs := odd_surplus w (U w) (U (U w)) (hU _) ((hU _).trans (hU _)) (hbc _)
  rw [hsum] at hden hs
  have hsur := congrArg (fun z => t^2 * z) hs
  have hle : ‖u - U u‖^2 ≤ (C t-3*t^2)*‖w‖^2 +
      (t*(1-t^2)+2*t^2)*‖v - U (U v)‖^2 := by
    rw [hdiff, hd, Complex.coe_smul, Complex.coe_smul]
    change ‖w + t • U w - t^2 • U (U w)‖^2 ≤ _
    unfold C
    linarith only [hden,hsur,mul_nonneg (sq_nonneg t)
      (sq_nonneg ‖v - U (U v) + U (U w)‖)]
  change 1/14 * _ ≤ 1/3 * _ - t * ⟪U v, u⟫_ℝ
  have hd' : 0 < D t := by linarith
  apply le_of_mul_le_mul_left _ hd'
  unfold w at hle
  linarith only [mul_le_mul_of_nonneg_left hle hd'.le,
    mul_le_mul_of_nonneg_right ha.le (sq_nonneg ‖v - U v‖),
    mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖v - U (U v)‖),
    mul_le_mul_of_nonneg_right hpos (sq_nonneg ‖u‖),
    congrArg (fun z => t*z) hgap]

end HGap
end YoungRuns
