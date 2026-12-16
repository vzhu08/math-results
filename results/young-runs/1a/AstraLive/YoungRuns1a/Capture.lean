import AstraLive.YoungRuns1a.Projected

namespace YoungRuns1a
open MeasureTheory Set Filter
open scoped ComplexConjugate
noncomputable section

def tile : Set Angle := Ioc (-(1/2)) (1/2) ×ˢ Ioc (-(1/2)) (1/2)

theorem torus_eq : torus = volume.restrict tile := by
  rw [torus, periodMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

theorem in_tile : ∀ᵐ θ ∂torus, θ ∈ tile := by
  rw [torus_eq]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

theorem integrable_torus {E : Type*} [NormedAddCommGroup E] {f : Angle → E}
    (h : Continuous f) : Integrable f torus := by
  rw [torus_eq]
  exact (h.integrableOn_Icc (a := (-(1/2),-(1/2))) (b := (1/2,1/2))).mono_set
    (fun θ hθ => ⟨⟨hθ.1.1.le,hθ.2.1.le⟩,⟨hθ.1.2,hθ.2.2⟩⟩)

theorem mode_continuous (p : Point) : Continuous (mode p) := by unfold mode phase; fun_prop

theorem weight_continuous : Continuous spectralWeight := by
  unfold spectralWeight mode phase
  fun_prop

theorem dual_continuous {u : Lattice} (hu : FiniteInput u) : Continuous (dual u) := by
  obtain ⟨s,h⟩ := hu.covers
  simp only [funext h.dual, alternant, mode, phase]
  fun_prop

theorem chord_lower {s : ℝ} (hs : s ∈ Ioc (-(1/2)) (1/2)) :
    16 * ‖s‖^2 ≤ ‖1 - star (phase 1 s)‖^2 := by
  have ha : |s| ≤ 1/2 := abs_le.mpr ⟨hs.1.le,hs.2⟩
  have hb : Real.pi * |s| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hc := Real.mul_le_sin (by positivity) hb
  rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hc
  have hr : (phase 1 s).re = Real.cos (2 * (Real.pi * |s|)) := by
    rw [phase, show ((1:ℤ):ℂ) * (2*Real.pi*Complex.I) * s =
      ((2*(Real.pi*s):ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, mul_neg, Real.cos_neg]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_one, Complex.normSq_eq_norm_sq, norm_star, phase_norm,
    one_mul, Complex.conj_re, Complex.star_def, Complex.conj_re, hr,
    Real.cos_two_mul, Real.norm_eq_abs]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * |s|), abs_nonneg s]

theorem spectral_lower {θ : Angle} (h : θ ∈ tile) : 16 * ‖θ‖^2 ≤ spectralWeight θ := by
  have hm : mode (direction .xyz (step 0)) θ = phase 1 θ.1 := by
    simp [mode, direction, freq, step, phase]
  have hn : mode (direction .xyz (step 2)) θ = phase 1 θ.2 := by
    simp [mode, direction, freq, step, phase]
  rw [Prod.norm_def, spectralWeight, Fin.sum_univ_three, hm, hn]
  rcases le_total ‖θ.1‖ ‖θ.2‖ with h' | h'
  · rw [max_eq_right h']
    exact (chord_lower h.2).trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left h']
    exact (chord_lower h.1).trans (le_add_of_nonneg_right (by positivity) |>.trans
      (le_add_of_nonneg_right (by positivity)))

/-- Mass in the elementary columns after a continuous cutoff. -/
def captured (χ : Angle → ℝ) (u : Lattice) :=
  ∫ θ, χ θ * ‖dual u θ‖^2 ∂torus

theorem cutoff_capture {χ : Angle → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : Continuous χ) (hn : ∀ θ, 0 ≤ χ θ) (hi : ∀ θ, ‖θ‖ < a → χ θ = 1)
    {u : Lattice} (hu : FiniteInput u) :
    6 * ‖projectQ u‖^2 ≤ captured χ u + (16*a^2)⁻¹ * (36 * energy u) := by
  have hd : Continuous (fun θ => ‖dual u θ‖^2) := (dual_continuous hu).norm.pow 2
  have hw : Integrable (fun θ => spectralWeight θ * ‖dual u θ‖^2) torus :=
    integrable_torus (weight_continuous.mul hd)
  have hiχ : Integrable (fun θ => χ θ * ‖dual u θ‖^2) torus := integrable_torus (hc.mul hd)
  have hp : 0 < 16*a^2 := by positivity
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (dual_energy hu) (inv_nonneg.mpr hp.le)))
  rw [← dual_parseval hu, captured, ← integral_const_mul,
    ← integral_add hiχ (hw.const_mul _)]
  refine integral_mono_ae (integrable_torus hd)
    (hiχ.add (hw.const_mul _)) ?_
  filter_upwards [in_tile] with θ hθ
  by_cases he : ‖θ‖ < a
  · rw [hi θ he, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hp.le)
      (mul_nonneg (spectralWeight_nonneg _) (sq_nonneg _)))
  · refine le_add_of_nonneg_of_le (mul_nonneg (hn _) (sq_nonneg _)) ?_
    rw [le_inv_mul_iff₀ hp]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le (not_lt.mp he) 2) (by norm_num : (0:ℝ) ≤ 16)).trans
      (spectral_lower hθ)) (sq_nonneg _)

end
end YoungRuns1a
