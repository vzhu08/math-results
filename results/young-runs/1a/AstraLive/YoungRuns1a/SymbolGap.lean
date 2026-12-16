import AstraLive.YoungRuns1a.WallDivision
import AstraLive.YoungRuns1a.Kernel
import AstraLive.YoungRuns1a.Subcritical
import AstraLive.YoungRuns1a.Approach

namespace YoungRuns1a
open Filter Set
open scoped Topology
noncomputable section

def lambda (s : ℝ) (θ : Angle) := symbol (radialT s) (X θ) (Y θ) (Z θ)
def quotientSymbol (θ : Angle) := ((vand θ : ℂ) / lambda 0 θ)

theorem turn_unit (i : Fin 3) (θ : Angle) : Complex.normSq (turn .xyz i θ) = 1 := by
  rw [Complex.normSq_eq_norm_sq,turn_norm,one_pow]

theorem critical_lower {θ : Angle} (h : θ ∈ tile) :
    ‖θ‖^2 ≤ 2 * (lambda 0 θ).re := by
  have he (i : Fin 3) : ‖1 - star (turn .xyz i θ)‖^2 = 2*(1 - (turn .xyz i θ).re) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,norm_star,turn_norm,one_mul,Complex.conj_re,
      Complex.star_def,Complex.conj_re]
    ring
  have hh : 16 * ‖θ‖^2 ≤ ∑ i : Fin 3, ‖1 - star (turn .xyz i θ)‖^2 := spectral_lower h
  simp only [Fin.sum_univ_three,he] at hh
  rw [lambda,symbol,radialT,sub_zero,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,one_div,inv_mul_eq_div,inv_mul_eq_div,inv_mul_eq_div]
  unfold X Y Z
  linarith only [hh, sq_nonneg ‖θ‖, critical_symbol_bound _ _ _
    (turn_unit 0 θ) (turn_unit 1 θ) (turn_unit 2 θ)]

theorem lambda_pos {s : ℝ} (hs : 0 < s) (ht : s ≤ 1/2) (θ : Angle) :
    s ≤ (lambda s θ).re := by
  have h := subcritical_mass (sub_nonneg.mpr ht) (sub_le_self _ hs.le)
  rw [sub_sub_cancel] at h
  exact h.trans (subcritical_symbol_bound _ (sub_nonneg.mpr ht) (sub_lt_self _ hs)
    _ _ _ (turn_unit 0 θ) (turn_unit 1 θ) (turn_unit 2 θ))

theorem lambda_continuous {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/2) : Continuous (lambda s) := by
  have hh (i : Fin 3) : Continuous (fun θ => runKernel (radialT s * turn .xyz i θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    refine tendsto_kernel (tendsto_const_nhds.mul ((turn_continuous _ _).tendsto θ))
      (den_unit_closed ?_).ne_zero
    rw [norm_mul,turn_norm,mul_one,radialT,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht)]
    exact sub_le_self _ hs
  exact continuous_const.sub (((hh 0).add (hh 1)).add (hh 2))

theorem quotient_bound {θ : Angle} (h : θ ∈ tile) : ‖quotientSymbol θ‖ ≤ 24 * ‖θ‖ := by
  rw [quotientSymbol,norm_div,Complex.norm_real,Real.norm_eq_abs]
  by_cases hz : lambda 0 θ = 0
  · rw [hz,norm_zero,div_zero]; positivity
  rw [div_le_iff₀ (norm_pos_iff.mpr hz)]
  have he := (critical_lower h).trans (mul_le_mul_of_nonneg_left
    (Complex.re_le_norm _) (by norm_num))
  exact (vand_bound θ).trans (by nlinarith only [mul_le_mul_of_nonneg_left he (norm_nonneg θ)])

theorem tile_of_small {θ : Angle} (h : ‖θ‖ < 1/2) : θ ∈ tile := by
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt] at h
  exact ⟨⟨h.1.1,h.1.2.le⟩,h.2.1,h.2.2.le⟩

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
    exact hv.continuousAt.div (lambda_continuous le_rfl (by norm_num)).continuousAt hn

end
end YoungRuns1a
