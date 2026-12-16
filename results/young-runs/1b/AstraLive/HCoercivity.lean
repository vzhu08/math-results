import AstraLive.HKernelDecay

/- Adapted from Coercivity with the H kernel and gap. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter
open scoped Topology InnerProductSpace
noncomputable section

theorem critical_exterior (u : Lattice) :
    ‖u‖^2 - ‖YoungRuns.projectQ u‖^2 ≤ (⟪L criticalH u,u⟫_ℂ).re := by
  have h (i : Fin 3) :
      ⟪oddRunWeight (YoungRuns.weightedStep criticalH i) (YoungRuns.projectQ u), YoungRuns.projectQ u⟫_ℂ =
      ⟪oddRunWeight (YoungRuns.weightedStep criticalH i) u, u⟫_ℂ := by
    rw [← compress_oddRunWeight i (criticalH_norm.le.trans (by norm_num))]
    simp only [mul_apply_eq_comp, YoungRuns.projectQ_inner, YoungRuns.projectQ_idem]
  have he : 0 ≤ (⟪L criticalH (YoungRuns.projectQ u),YoungRuns.projectQ u⟫_ℂ).re := by
    unfold L
    linarith only [critical_energy (YoungRuns.projectQ u), YoungRuns.energy_nonneg (YoungRuns.projectQ u)]
  simp only [L, kernelH, oddWalkKernel, sub_apply, one_apply_eq_self, sum_apply,
    inner_sub_left, sum_inner, h, Complex.sub_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at he ⊢
  linarith only [he]

def scaleM (a : ℝ) := 6 + 12 * 36 * (16*a^2)⁻¹

theorem elementary_coercive {χ : Angle → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : Continuous χ) (hn : ∀ θ, 0 ≤ χ θ) (hi : ∀ θ, ‖θ‖ < a → χ θ = 1)
    {u : Lattice} (hu : FiniteInput u) :
    6 * ‖u‖^2 ≤ scaleM a * (⟪L criticalH u,u⟫_ℂ).re + captured χ u := by
  unfold scaleM
  have he := critical_exterior u
  have hh := critical_energy u
  rw [same_project] at he
  rw [same_energy] at hh
  rw [L] at he ⊢
  linarith only [he, cutoff_capture ha hc hn hi hu,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (16*a^2)⁻¹)]

def correctedBase (a : ℝ) (F : Operator) := (scaleM a : ℂ) • L criticalH + F

/-- The Haar measure here has mass one. A budget of two units in the
quadratic form still leaves the corrected operator bounded below by four. -/
theorem correction_coercive {χ : Angle → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : Continuous χ) (hn : ∀ θ, 0 ≤ χ θ) (hi : ∀ θ, ‖θ‖ < a → χ θ = 1)
    {F B : Operator}
    (hf : ∀ u : Lattice, FiniteInput u → captured χ u ≤ (⟪F u,u⟫_ℂ).re + ‖u‖^2)
    (hb : ∀ u : Lattice, FiniteInput u → ‖⟪B u,u⟫_ℂ‖ ≤ ‖u‖^2) :
    (∀ u, 5 * ‖u‖^2 ≤ (⟪correctedBase a F u,u⟫_ℂ).re) ∧
    (∀ u, 4 * ‖u‖^2 ≤ (⟪(correctedBase a F+B) u,u⟫_ℂ).re) := by
  have h : ∀ u, 5 * ‖u‖^2 ≤ (⟪correctedBase a F u,u⟫_ℂ).re := by
    apply coercive_of_finite
    intro u hu
    rw [correctedBase, add_apply, smul_apply, inner_add_left, inner_smul_left,
      Complex.add_re, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith only [elementary_coercive ha hc hn hi hu, hf u hu]
  refine ⟨h,coercive_of_finite ?_⟩
  intro u hu
  rw [add_apply, inner_add_left, Complex.add_re]
  linarith only [h u, (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hb u hu))]

theorem corrected_inverse {χ : Angle → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : Continuous χ) (hn : ∀ θ, 0 ≤ χ θ) (hi : ∀ θ, ‖θ‖ < a → χ θ = 1)
    {F B : Operator}
    (hf : ∀ u : Lattice, FiniteInput u → captured χ u ≤ (⟪F u,u⟫_ℂ).re + ‖u‖^2)
    (hb : ∀ u : Lattice, FiniteInput u → ‖⟪B u,u⟫_ℂ‖ ≤ ‖u‖^2)
    (hl : Localized F) (hs : ∀ u, Rapid (B u)) :
    ∃ Q : rapidSpace ≃ₗ[ℂ] rapidSpace, ∀ u : rapidSpace,
      (Q u).val = (correctedBase a F+B) u.val := by
  obtain ⟨h₁,h₂⟩ := correction_coercive ha hc hn hi hf hb
  refine corrected_rapid_inverse (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 4)
    h₁ h₂ ?_ hs
  rw [correctedBase, ← sub_neg_eq_add]
  exact ((L_localized (criticalH_norm.le.trans (by norm_num))).scale _).sub
    (by
      have he : (-1:ℂ) • F = -F := by
        apply ContinuousLinearMap.ext
        intro u
        rw [smul_apply, neg_apply, neg_one_smul]
      rw [← he]
      exact hl.scale _)

end
end YoungRuns1b
