import AstraLive.YoungRuns1a.SymbolGap

namespace YoungRuns1a
open Filter
open scoped Topology ContDiff
noncomputable section

def residualColumns (a s : ℝ) : Columns := fun p θ =>
  (cutoff a θ : ℂ) * (residue (s,θ) p.1 p.2 / lambda s θ)

theorem quotient_coord {g : Local → Lattice} {θ : Angle}
    (h : Lifted 0 (tilt (residue (0,θ))) (vand θ • g (0,θ))) (p : Cell) :
    residue (0,θ) p.1 p.2 / lambda 0 θ =
      (3/4:ℂ)^(p.1+p.2) * (quotientSymbol θ * (g (0,θ)).val (liftCell p)) := by
  have he := h.coord p
  simp only [lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,pow_zero,one_mul,tilt] at he
  rw [quotientSymbol,div_mul_eq_mul_div,he,← mul_div_assoc,← mul_assoc,← mul_pow]
  norm_num

theorem quotient_control :
    ∀ᶠ θ : Angle in 𝓝 0, ∀ p : Cell,
      ContinuousAt (fun x => residue (0,x) p.1 p.2 / lambda 0 x) θ ∧
      ‖residue (0,θ) p.1 p.2 / lambda 0 θ‖ ≤ (1/16)*(3/4)^(p.1+p.2) := by
  obtain ⟨g,hg,he⟩ := residue_quotient
  have hd : Continuous (fun θ => g (0,θ)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hh : ∀ᶠ θ : Angle in 𝓝 0,
      Lifted 0 (tilt (residue (0,θ))) (vand θ • g (0,θ)) :=
    ((continuous_const.prodMk continuous_id).tendsto _).eventually he
  have hz := quotient_continuous (tile_of_small
    (by norm_num : ‖(0:Angle)‖ < 1/2))
  have ht : Tendsto (fun θ : Angle => ‖quotientSymbol θ‖ * ‖g (0,θ)‖) (𝓝 0) (𝓝 0) := by
    simpa only [quotient_zero, norm_zero, zero_mul] using hz.tendsto.norm.mul
      (hd.tendsto 0).norm
  filter_upwards [eventually_eventually_nhds.mpr hh,hh,
    Metric.ball_mem_nhds (0:Angle) (by norm_num : (0:ℝ) < 1/2),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
    with θ hθ hf hb hc
  intro p
  constructor
  · rw [Metric.mem_ball,dist_zero_right] at hb
    have hl := (lp.evalCLM ℂ (fun _ : Point => ℂ) 2 (liftCell p)).continuous.comp hd
    refine ((continuousAt_const (y := (3/4:ℂ)^(p.1+p.2))).mul
      ((quotient_continuous (tile_of_small hb)).mul hl.continuousAt)).congr ?_
    filter_upwards [hθ] with y hy
    exact (quotient_coord hy p).symm
  · rw [quotient_coord hf p,norm_mul,norm_mul,norm_pow,
      show ‖(3/4:ℂ)‖ = 3/4 by norm_num,mul_comm (1/16:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _)).trans
        (le_of_lt hc)) (by positivity)

def Tiny (φ : Columns) : Prop := (∀ p, Continuous (φ p)) ∧
  ∀ p θ, ‖φ p θ‖ ≤ (1/16) * (3/4)^(p.1+p.2)

theorem tiny_residual : ∀ᶠ a in 𝓝[>] (0:ℝ), Tiny (residualColumns a 0) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp quotient_control
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ε / 2)] with a ha
  constructor
  · intro p
    apply continuous_iff_continuousAt.mpr
    intro θ
    rcases le_or_gt ‖θ‖ (2*a) with hθ|hθ
    · have he : dist θ 0 < ε := by rw [dist_zero_right]; linarith [ha.2]
      exact (Complex.continuous_ofReal.comp (cutoff_smooth a).continuous).continuousAt.mul
        (h he p).1
    · apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hθ)] with x hx
      simp [residualColumns,cutoff_outer ha.1 (le_of_lt hx)]
  · intro p θ
    rcases le_or_gt ‖θ‖ (2*a) with hθ|hθ
    · have he : dist θ 0 < ε := by rw [dist_zero_right]; linarith [ha.2]
      rw [residualColumns,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_abs _ _)).trans (h he p).2
    · simp only [residualColumns,cutoff_outer ha.1 hθ.le,Complex.ofReal_zero,zero_mul,norm_zero]
      positivity

end
end YoungRuns1a
