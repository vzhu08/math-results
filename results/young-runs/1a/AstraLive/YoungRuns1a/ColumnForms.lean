import AstraLive.YoungRuns1a.SpectralOperator

namespace YoungRuns1a
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace Classical
noncomputable section

variable {φ ψ : Columns} {F G : Operator} {χ : Angle → ℝ}

theorem Represents.sub (hF : Represents φ F) (hG : Represents ψ G)
    (hf : ∀ p, Continuous (φ p)) (hg : ∀ p, Continuous (ψ p)) :
    Represents (φ-ψ) (F-G) := by
  intro u hu
  funext x
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hF u hu, hG u hu]
  simp only [fill, coeffIntegral, Pi.sub_apply, sub_mul]
  split
  · exact (integral_sub (integrable_torus ((hf _).mul (signal_continuous hu)))
      (integrable_torus ((hg _).mul (signal_continuous hu)))).symm
  · exact sub_zero _

theorem Represents.inner (hF : Represents φ F) (hf : ∀ p, Continuous (φ p))
    {u : Lattice} {s : Finset Cell} (hu : FiniteInput u) (hs : Covers u s) :
    ⟪u,F u⟫_ℂ = ∫ θ, (∑ p ∈ s, conj (u.val (liftCell p)) * φ p θ) * dual u θ ∂torus := by
  have hr := finite_rapid hu
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := s.image liftCell) (fun x hx => by
    by_cases h : Quadrant x
    · have he := hs x hx
      rw [projectQ_apply, ite_eq_left h] at he
      rw [he, inner_zero_left]
    · rw [hF.off hr h, inner_zero_right]), Finset.sum_image lift_injective.injOn]
  have hi (p : Cell) : Integrable (fun θ =>
      conj (u.val (liftCell p)) * (φ p θ * dual u θ)) torus :=
    integrable_torus (continuous_const.mul ((hf p).mul (dual_continuous hu)))
  simp only [Finset.sum_mul, mul_assoc, integral_finsetSum _ (fun p _ => hi p),
    integral_const_mul, hF.apply hr, signal_finite hu, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro p _
  exact mul_comm _ _

def cutColumn (χ : Angle → ℝ) : Columns := fun p θ => (χ θ : ℂ) * alternant p θ

theorem cut_continuous (hc : Continuous χ) (p : Cell) : Continuous (cutColumn χ p) :=
  (Complex.continuous_ofReal.comp hc).mul (alternant_continuous _)

theorem cut_bound (hc : Continuous χ) (hh : ∀ θ, |χ θ| ≤ 1) :
    ColumnBound (cutColumn χ) 6 := by
  intro s v
  have he (θ : Angle) :
      ∑ p ∈ s, v p * cutColumn χ p θ = (χ θ : ℂ) * elementary s v θ := by
    unfold cutColumn elementary
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have ha : Continuous (elementary s v) := continuous_finsetSum _
    fun p _ => continuous_const.mul (alternant_continuous _)
  simp only [he]
  rw [← elementary_parseval s v]
  apply integral_mono (integrable_torus (((Complex.continuous_ofReal.comp hc).mul ha).norm.pow 2))
    (integrable_torus (ha.norm.pow 2))
  intro θ
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hh _)

theorem cut_form (hc : Continuous χ) (hF : Represents (cutColumn χ) F)
    {u : Lattice} (hu : FiniteInput u) :
    (⟪F u,u⟫_ℂ).re = captured χ u := by
  obtain ⟨s,hs⟩ := hu.covers
  have he (θ : Angle) :
      ∑ p ∈ s, conj (u.val (liftCell p)) * cutColumn χ p θ =
        (χ θ : ℂ) * conj (dual u θ) := by
    rw [hs.dual, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_mul, starRingEnd_self_apply, cutColumn, mul_left_comm]
  rw [← inner_conj_symm, Complex.conj_re, hF.inner (cut_continuous hc) hu hs]
  simp only [he, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, captured]

theorem near_cut_form (hc : Continuous χ) (hh : ∀ θ, |χ θ| ≤ 1)
    (hF : Represents φ F) (hf : ∀ p, Continuous (φ p))
    (he : ColumnBound (φ-cutColumn χ) (1/6)) {u : Lattice} (hu : FiniteInput u) :
    captured χ u ≤ (⟪F u,u⟫_ℂ).re + ‖u‖^2 := by
  obtain ⟨T,hT⟩ := (cut_bound hc hh).operator (by norm_num) (cut_continuous hc)
  have hb := (hF.sub hT hf (cut_continuous hc)).small he
    (fun p => (hf p).sub (cut_continuous hc p)) (finite_rapid hu)
  rw [← cut_form hc hT hu]
  have ha := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hb)
  rw [sub_apply, inner_sub_left, Complex.sub_re] at ha
  linarith

end
end YoungRuns1a
