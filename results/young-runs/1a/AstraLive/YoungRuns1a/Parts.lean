import AstraLive.YoungRuns1a.TestFunction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace YoungRuns1a
open MeasureTheory
open scoped ContDiff
noncomputable section

variable {f b : ScalarField}

theorem modal_step (hf : TestFunction f) (p : Point) (v : Angle) :
    exponent p v * modal f p = -modal (diff v f) p := by
  let : (volume : Measure Angle).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hm : ContDiff ℝ ∞ (mode p) := (mode_smooth _).of_le (by simp)
  have hd := hf.diff v
  have h₁ := hd.mul hm
  have h₂ := hf.mul (diff_smooth hm v)
  have h₃ := hf.mul hm
  have he : (∫ θ, f θ * diff v (mode p) θ) = -∫ θ, diff v f θ * mode p θ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      h₁.integrable h₂.integrable h₃.integrable
      (fun θ _ => hf.smooth.differentiable (by simp) θ)
      (fun θ _ => hm.differentiable (by simp) θ)
  rw [modal, modal, h₁.to_volume, h₃.to_volume, ← he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  rw [diff_mode, mul_left_comm]

def envelope (f b : ScalarField) (n : ℕ) (θ : Angle) := f θ * b θ ^ n

theorem TestFunction.envelope (hf : TestFunction f) (hb : ContDiff ℝ ∞ b) (n : ℕ) :
    TestFunction (YoungRuns1a.envelope f b n) := hf.mul (hb.pow n)

theorem diff_envelope (hf : TestFunction f) (hb : ContDiff ℝ ∞ b) (n : ℕ)
    (v θ : Angle) :
    diff v (envelope f b n) θ = envelope (diff v f) b n θ +
      (n:ℂ) * envelope (fun q => f q * diff v b q) b (n-1) θ := by
  have h := ((hf.smooth.differentiable (by simp) θ).hasFDerivAt.mul
    ((hb.differentiable (by simp) θ).hasFDerivAt.pow n)).fderiv
  change fderiv ℝ (f * (fun x => b x ^ n)) θ v = _
  unfold diff envelope
  rw [h]
  simp [nsmul_eq_mul]
  ring

theorem modal_envelope (hf : TestFunction f) (hb : ContDiff ℝ ∞ b)
    (n : ℕ) (p : Point) (v : Angle) :
    ‖exponent p v‖ * ‖modal (envelope f b n) p‖ ≤
      ‖modal (envelope (diff v f) b n) p‖ +
        n * ‖modal (envelope (fun θ => f θ * diff v b θ) b (n-1)) p‖ := by
  have hi (g : ScalarField) (hg : TestFunction g) (m : ℕ) :
      Integrable (fun θ => envelope g b m θ * mode p θ) torus :=
    integrable_torus ((hg.envelope hb _).smooth.continuous.mul (mode_continuous _))
  have hd := hi _ (hf.diff v) n
  have he := hi _ (hf.mul (diff_smooth hb v)) (n-1)
  rw [← norm_mul, modal_step (hf.envelope hb n), norm_neg]
  simp only [modal, diff_envelope hf hb, add_mul, mul_assoc (n:ℂ),
    integral_add hd (he.const_mul _), integral_const_mul]
  exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_natCast])

end
end YoungRuns1a
