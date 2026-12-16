import AstraLive.YoungRuns1a.Capture

namespace YoungRuns1a
open MeasureTheory Filter
open scoped ComplexConjugate Classical
noncomputable section

abbrev Columns := Cell → Angle → ℂ

/-- A bound for finite synthesis of a family of columns. -/
def ColumnBound (φ : Columns) (C : ℝ) :=
  ∀ (s : Finset Cell) (v : Cell → ℂ),
    (∫ θ, ‖∑ p ∈ s, v p * φ p θ‖^2 ∂torus) ≤ C * ∑ p ∈ s, ‖v p‖^2

def powerIntegral (f : Angle → ℂ) := ∫ θ, ‖f θ‖^2 ∂torus

theorem power_nonneg (f : Angle → ℂ) : 0 ≤ powerIntegral f :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem power_product {f g : Angle → ℂ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    2*c*‖∫ θ, f θ * g θ ∂torus‖ ≤ powerIntegral f + c^2 * powerIntegral g := by
  by_cases hc : 0 ≤ c
  · have h₁ : Integrable (fun θ => ‖f θ‖^2) torus := integrable_torus (hf.norm.pow 2)
    have h₂ : Integrable (fun θ => ‖g θ‖^2) torus := integrable_torus (hg.norm.pow 2)
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity :
      0 ≤ 2*c)).trans ?_
    unfold powerIntegral
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ (h₂.const_mul _)]
    apply integral_mono ((integrable_torus (hf.mul hg).norm).const_mul _) (h₁.add (h₂.const_mul _))
    intro θ
    simp only [Pi.mul_apply, Pi.add_apply, norm_mul]
    nlinarith only [sq_nonneg (‖f θ‖ - c*‖g θ‖)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)).trans
      (add_nonneg (power_nonneg _) (mul_nonneg (sq_nonneg _) (power_nonneg _)))

variable {φ : Columns} {C : ℝ} {f : Angle → ℂ}

def coeffIntegral (φ : Columns) (f : Angle → ℂ) (p : Cell) : ℂ :=
  ∫ θ, φ p θ * f θ ∂torus

theorem ColumnBound.partial (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) (hf : Continuous f) (s : Finset Cell) :
    ∑ p ∈ s, ‖coeffIntegral φ f p‖^2 ≤ C * powerIntegral f := by
  let v (p : Cell) := conj (coeffIntegral φ f p)
  let g (θ : Angle) := ∑ p ∈ s, v p * φ p θ
  have hg : Continuous g := continuous_finsetSum _ fun p _ => continuous_const.mul (hp p)
  have he : (∫ θ, g θ * f θ ∂torus) = ((∑ p ∈ s, ‖coeffIntegral φ f p‖^2 : ℝ) : ℂ) := by
    simp only [g, Finset.sum_mul, mul_assoc, Complex.ofReal_sum]
    have hI (p : Cell) : Integrable (fun θ => v p * (φ p θ * f θ)) torus := integrable_torus
      (continuous_const.mul ((hp p).mul hf))
    rw [integral_finsetSum _ (fun p _ => hI p)]
    apply Finset.sum_congr rfl
    intro p _
    rw [integral_const_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    rfl
  have he' : powerIntegral g ≤ C * ∑ p ∈ s, ‖coeffIntegral φ f p‖^2 := by
    simpa only [powerIntegral, g, v, Complex.norm_conj] using h s v
  have hq := power_product hg hf C
  rw [he, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg
    (fun _ _ => sq_nonneg _))] at hq
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [he', hq]

theorem ColumnBound.summable (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) (hf : Continuous f) :
    Summable (fun p => ‖coeffIntegral φ f p‖^2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (h.partial hc hp hf)

theorem ColumnBound.bessel (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) (hf : Continuous f) :
    ∑' p, ‖coeffIntegral φ f p‖^2 ≤ C * powerIntegral f :=
  le_of_tendsto' (h.summable hc hp hf).hasSum (h.partial hc hp hf)

end
end YoungRuns1a
