import AstraLive.YoungRuns1a.AngularSymbol

namespace YoungRuns1a
open Set Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem lambda_signed {s : ℝ} (hs : s ∈ Icc 0 (1/2)) (a b : ℝ) :
    lambda s (a,b) = 1 + (signedG (s,a) + signedG (s,b) + signedG (s,-a-b)) := by
  rw [lambda,symbol,X_formula,Y_formula,Z_formula]
  simp only [signedG_eq hs]
  ring

theorem lambda_slice (u : ℝ) : lambda 0 (u,0) =
    ((u^2 : ℝ) : ℂ) * (quadG (0,u) + quadG (0,-u)) := by
  have hz : (0:ℝ) ∈ Icc 0 (1/2) := by norm_num
  have he := constantG hz
  rw [lambda_signed hz,sub_zero,signedG_quad 0 u,signedG_quad 0 (-u),neg_sq,Complex.ofReal_neg]
  rw [Complex.ofReal_zero,zero_mul] at he
  linear_combination he

theorem lambda_slice_im (u : ℝ) : (lambda 0 (u,0)).im = 0 := by
  have he : phase 1 (-u) = conj (phase 1 u) := by
    unfold phase
    rw [← Complex.exp_conj]
    simp [map_ofNat]
  have hc : runKernel (radialT 0 * phase 1 (-u)) = conj (runKernel (radialT 0 * phase 1 u)) := by
    simp [map_ofNat,he,runKernel,radialT]
  have hr : (runKernel (radialT 0 * phase 1 0)).im = 0 := by
    norm_num [radialT,runKernel,phase]
  rw [lambda,symbol,X_formula,Y_formula,Z_formula,sub_zero,hc]
  simp [Complex.add_im,hr]

theorem quadG_im : (quadG (0,0)).im = 0 := by
  have hc : Continuous (fun u : ℝ => (quadG (0,u)).im + (quadG (0,-u)).im) := by
    have h := quadG_smooth.continuous
    fun_prop
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), (quadG (0,u)).im + (quadG (0,-u)).im = 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with u hu
    have hi := lambda_slice_im u
    rw [lambda_slice,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.add_im] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (ne_of_gt hu))
  have h := tendsto_nhds_unique
    (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' he) tendsto_const_nhds
  simp only [neg_zero] at h
  linarith

theorem quadG_pos : 0 < (quadG (0,0)).re := by
  have hc : Continuous (fun u : ℝ => 2*((quadG (0,u)).re + (quadG (0,-u)).re)) := by
    have h := quadG_smooth.continuous
    fun_prop
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), 1 ≤ 2*((quadG (0,u)).re + (quadG (0,-u)).re) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with u hu
    have hn : ‖(u,(0:ℝ))‖ = u := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_of_nonneg hu.1.le]
    have hl := critical_lower (θ := (u,0)) (tile_of_small (hn.trans_lt hu.2))
    rw [hn,lambda_slice,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re] at hl
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hu.1)).mp
    linarith
  have h := ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) he
  simp only [neg_zero] at h
  linarith

end
end YoungRuns1a
