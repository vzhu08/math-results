import AstraLive.YoungRuns1a.Capture
import AstraLive.YoungRuns1a.KernelDecay

namespace YoungRuns1a
open Filter
open scoped Topology InnerProductSpace
noncomputable section

theorem critical_exterior (u : Lattice) :
    ‖u‖^2 - ‖projectQ u‖^2 ≤ (⟪L (1/2) u,u⟫_ℂ).re := by
  have h (i : Fin 3) :
      ⟪runWeight (weightedStep (1/2) i) (projectQ u), projectQ u⟫_ℂ =
      ⟪runWeight (weightedStep (1/2) i) u, u⟫_ℂ := by
    rw [← compress_runWeight i (by norm_num : ‖(1/2:ℂ)‖ ≤ 1/2)]
    simp only [mul_apply_eq_comp, projectQ_inner, projectQ_idem]
  have he : 0 ≤ (⟪L (1/2) (projectQ u),projectQ u⟫_ℂ).re := by
    linarith only [critical_energy (projectQ u), energy_nonneg (projectQ u)]
  simp only [L, walkKernel, sub_apply, one_apply_eq_self, sum_apply,
    inner_sub_left, sum_inner, h, Complex.sub_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at he ⊢
  linarith only [he]

def scaleM (a : ℝ) := 6 + 21 * 36 * (16*a^2)⁻¹

theorem elementary_coercive {χ : Angle → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : Continuous χ) (hn : ∀ θ, 0 ≤ χ θ) (hi : ∀ θ, ‖θ‖ < a → χ θ = 1)
    {u : Lattice} (hu : FiniteInput u) :
    6 * ‖u‖^2 ≤ scaleM a * (⟪L (1/2) u,u⟫_ℂ).re + captured χ u := by
  unfold scaleM
  linarith only [critical_exterior u, cutoff_capture ha hc hn hi hu,
    mul_le_mul_of_nonneg_left (critical_energy u) (by positivity : 0 ≤ (16*a^2)⁻¹)]

theorem coercive_of_finite {T : Operator} {c : ℝ}
    (h : ∀ u : Lattice, FiniteInput u → c * ‖u‖^2 ≤ (⟪T u,u⟫_ℂ).re) (u : Lattice) :
    c * ‖u‖^2 ≤ (⟪T u,u⟫_ℂ).re := by
  let v (s : Finset Point) : Lattice := ∑ x ∈ s, lp.single 2 x (u.val x)
  have hv (s : Finset Point) : FiniteInput (v s) := by
    refine ⟨s,fun x hx => ?_⟩
    change lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x (∑ y ∈ s, lp.single 2 y (u.val y)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro y hy
    change (lp.single 2 y (u.val y) : Lattice).val x = 0
    simp [lp.single_apply, show x ≠ y from fun he => hx (he.symm ▸ hy)]
  have ht : Tendsto v atTop (𝓝 u) := lp.hasSum_single (by norm_num) u
  exact le_of_tendsto_of_tendsto' ((ht.norm.pow 2).const_mul c)
    (Complex.continuous_re.continuousAt.tendsto.comp
      (((T.continuous.tendsto u).comp ht).inner ht)) (fun s => h (v s) (hv s))

def correctedBase (a : ℝ) (F : Operator) := (scaleM a : ℂ) • L (1/2) + F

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

theorem Localized.scale {A : Operator} (hA : Localized A) (c : ℂ) :
    Localized (c • A) := by
  intro n
  obtain ⟨f,hf,h⟩ := hA n
  refine ⟨_, hf.mul_left ‖c‖, fun x d => ?_⟩
  change radius d ^ n * ‖c * entry A x (x+d)‖ ≤ _
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h x d) (norm_nonneg _)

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
  exact ((L_localized (by norm_num)).scale _).sub
    (by
      have he : (-1:ℂ) • F = -F := by
        apply ContinuousLinearMap.ext
        intro u
        rw [smul_apply, neg_apply, neg_one_smul]
      rw [← he]
      exact hl.scale _)

end
end YoungRuns1a
