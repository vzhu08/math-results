import AstraLive.HFourierLift
import AstraLive.PeerSymbolGap
import AstraLive.OddRunSymbolProof

/- H specialization of SymbolGap. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter Set
open scoped Topology
noncomputable section

def lambda (s : ℝ) (θ : Angle) := symbol (radialT s) (X θ) (Y θ) (Z θ)
def quotientSymbol (θ : Angle) := ((vand θ : ℂ) / lambda 0 θ)

theorem critical_lower {θ : Angle} (h : θ ∈ tile) :
    ‖θ‖^2 ≤ 2 * (lambda 0 θ).re := by
  have he (i : Fin 3) : ‖1 - star (turn .xyz i θ)‖^2 = 2*(1 - (turn .xyz i θ).re) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,norm_star,turn_norm,one_mul,Complex.conj_re,
      Complex.star_def,Complex.conj_re]
    ring
  have hh : 16 * ‖θ‖^2 ≤ ∑ i : Fin 3, ‖1 - star (turn .xyz i θ)‖^2 := spectral_lower h
  simp only [Fin.sum_univ_three,he] at hh
  rw [lambda,symbol,radialT,sub_zero, Complex.sub_re,Complex.one_re,Complex.add_re,Complex.add_re]
  unfold X Y Z
  have hc (i : Fin 3) := YoungRuns.critical_odd_symbol_gap _ (turn_unit i θ)
  linarith only [hh, sq_nonneg ‖θ‖,hc 0,hc 1,hc 2]

theorem lambda_pos {s : ℝ} (hs : 0 < s) (ht : s ≤ criticalH) (θ : Angle) :
    s ≤ (lambda s θ).re := by
  let t := criticalH-s
  have hn : 0 ≤ t := sub_nonneg.mpr ht
  have hl : t < criticalH := sub_lt_self _ hs
  have hh (i : Fin 3) : (YoungRuns.oddSymbol (radialT s * turn .xyz i θ)).re ≤ t/(1+t-t^2) := by
    apply YoungRuns.subcritical_odd_symbol_gap hn hl
    rw [norm_mul,turn_norm,mul_one,radialT,Complex.norm_real,Real.norm_of_nonneg hn]
  have hd : 0 < 1+t-t^2 := by nlinarith [oddCritical_half]
  have he : s ≤ 1-3*(t/(1+t-t^2)) := by
    rw [le_sub_comm,← mul_div_assoc,div_le_iff₀ hd]
    have hr : (criticalH-t)*(2+criticalH+t) = 1-2*t-t^2 := by
      linarith [YoungRuns.oddCritical_eq]
    have ht' : criticalH-t = s := by unfold t; ring
    rw [ht'] at hr
    linarith only [hr,mul_le_mul_of_nonneg_left
      (show 1+t-t^2 ≤ 2+criticalH+t by nlinarith [criticalH_positive]) hs.le]
  rw [lambda,symbol,Complex.sub_re,Complex.one_re,Complex.add_re,Complex.add_re]
  unfold X Y Z
  linarith only [he,hh 0,hh 1,hh 2]

theorem lambda_continuous {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ criticalH) : Continuous (lambda s) := by
  have hh (i : Fin 3) : Continuous (fun θ => YoungRuns.oddSymbol (radialT s * turn .xyz i θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    refine YoungRuns.tendsto_kernel (tendsto_const_nhds.mul ((turn_continuous _ _).tendsto θ))
      (YoungRuns.den_unit_closed ?_).ne_zero
    rw [norm_mul,turn_norm,mul_one]
    exact radiusH_le ⟨hs,ht.trans oddCritical_half⟩
  exact continuous_const.sub (((hh 0).add (hh 1)).add (hh 2))

theorem quotient_bound {θ : Angle} (h : θ ∈ tile) : ‖quotientSymbol θ‖ ≤ 24 * ‖θ‖ := by
  rw [quotientSymbol,norm_div,Complex.norm_real,Real.norm_eq_abs]
  by_cases hz : lambda 0 θ = 0
  · rw [hz,norm_zero,div_zero]; positivity
  rw [div_le_iff₀ (norm_pos_iff.mpr hz)]
  have he := (critical_lower h).trans (mul_le_mul_of_nonneg_left
    (Complex.re_le_norm _) (by norm_num))
  exact (vand_bound θ).trans (by nlinarith only [mul_le_mul_of_nonneg_left he (norm_nonneg θ)])

theorem quotient_zero : quotientSymbol 0 = 0 := by simp [quotientSymbol,vand,YoungRuns.wallProduct]

theorem quotient_continuous {θ : Angle} (h : θ ∈ tile) : ContinuousAt quotientSymbol θ := by
  by_cases hz : θ = 0
  · subst θ
    rw [ContinuousAt,quotient_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he : Tendsto (fun θ : Angle => 24 * ‖θ‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0:Angle)).const_mul (24:ℝ)
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
    filter_upwards [Metric.ball_mem_nhds (0:Angle) (by norm_num : (0:ℝ) < 1/2)] with x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact quotient_bound (tile_of_small hx)
  · have hn : lambda 0 θ ≠ 0 := by
      intro he
      have hl := critical_lower h
      rw [he,Complex.zero_re,mul_zero] at hl
      exact (not_le_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hz))) hl
    have hv : Continuous (fun θ => (vand θ : ℂ)) := by unfold vand YoungRuns.wallProduct; fun_prop
    exact hv.continuousAt.div (lambda_continuous le_rfl criticalH_positive.le).continuousAt hn

end
end YoungRuns1b
