import AstraLive.OddAngularSymbol

/-! Determine the sign of the quadratic angular coefficient from the
unit circle inequality. An exact numerical evaluation is unnecessary. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff ComplexConjugate

def quadH := divSecond (divSecond signedH)

theorem quadH_smooth : ContDiff ℝ ∞ quadH :=
  smooth_divSecond (smooth_divSecond signedH_smooth)

theorem signedH_quad (s u : ℝ) : signedH (s,u) =
    signedH (s,0) + (u : ℂ) * divSecond signedH (s,0) + ((u^2 : ℝ) : ℂ) * quadH (s,u) := by
  rw [divSecond_spec signedH_smooth s u,
    divSecond_spec (smooth_divSecond signedH_smooth) s u, smul_add, ← mul_smul]
  rw [← add_assoc, ← Complex.coe_smul, ← Complex.coe_smul]
  simp only [smul_eq_mul, sq, quadH]

theorem signedH_conj (u : ℝ) : signedH (0,-u) = conj (signedH (0,u)) := by
  have hz : (0 : ℝ) ∈ Icc 0 criticalH := ⟨le_rfl, criticalH_positive.le⟩
  simp [signedH_eq hz, phase_neg, oddSymbol, oddDenominator]

theorem signedH_origin : signedH (0,0) = -(1/3 : ℂ) := by
  have h := oddConstant (s := 0) ⟨le_rfl, criticalH_positive.le⟩
  rw [Complex.ofReal_zero, zero_mul] at h
  linear_combination h / 3

theorem quadH_symm (u : ℝ) : ((u^2 : ℝ) : ℂ) * (quadH (0,u) + quadH (0,-u)) =
    signedH (0,u) + conj (signedH (0,u)) + 2/3 := by
  rw [← signedH_conj, signedH_quad 0 u, signedH_quad 0 (-u), signedH_origin, neg_sq,
    Complex.ofReal_neg]
  ring

theorem quadH_im : (quadH (0,0)).im = 0 := by
  have he (u : ℝ) (hu : u ≠ 0) : (quadH (0,u)).im + (quadH (0,-u)).im = 0 := by
    have hi := congrArg Complex.im (quadH_symm u)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.add_im, Complex.conj_im, add_neg_cancel, zero_add] at hi
    norm_num at hi
    exact hi.resolve_left hu
  have hc : Continuous (fun u : ℝ => (quadH (0,u)).im + (quadH (0,-u)).im) := by
    have h := quadH_smooth.continuous
    fun_prop
  have h := tendsto_nhds_unique
    (((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
      (f₂ := fun _ => (0 : ℝ)) (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact he u hu)) tendsto_const_nhds
  simp only [neg_zero] at h
  linarith

theorem quadH_lower (u : ℝ) (hu : u ≠ 0) :
    (Real.sin u / u)^2 / 6 ≤ (quadH (0,u)).re + (quadH (0,-u)).re := by
  have hz : (0 : ℝ) ∈ Icc 0 criticalH := ⟨le_rfl, criticalH_positive.le⟩
  have he := congrArg Complex.re (quadH_symm u)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.conj_re, signedH_eq hz, sub_zero, Complex.neg_re] at he
  norm_num at he
  have hg := critical_odd_symbol_gap (phase u)
    (by simp [Complex.normSq_eq_norm_sq])
  rw [phase_re] at hg
  rw [div_pow, div_right_comm, div_le_iff₀ (sq_pos_of_ne_zero hu), mul_comm _ (u^2)]
  linarith [Real.sin_sq_add_cos_sq u, sq_nonneg (1 - Real.cos u)]

theorem quadH_pos : 0 < (quadH (0,0)).re := by
  have hc : Continuous (fun u : ℝ => (quadH (0,u)).re + (quadH (0,-u)).re) := by
    have h := quadH_smooth.continuous
    fun_prop
  have hs := (Real.tendsto_sin_div_nhdsNE_zero.pow 2).div_const 6
  have h := le_of_tendsto_of_tendsto hs ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with u hu; exact quadH_lower u hu)
  simp only [neg_zero] at h
  linarith

end YoungRuns
