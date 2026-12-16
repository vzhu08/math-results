import AstraLive.YoungRuns1a.Mixed

namespace YoungRuns1a
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

abbrev ScalarField := Angle → ℂ

def diff (v : Angle) (f : ScalarField) (x : Angle) := fderiv ℝ f x v

structure TestFunction (f : ScalarField) : Prop where
  smooth : ContDiff ℝ ∞ f
  vanishes : ∀ θ, 1/3 < ‖θ‖ → f θ = 0

variable {f g : ScalarField}

theorem diff_smooth (hf : ContDiff ℝ ∞ f) (v : Angle) : ContDiff ℝ ∞ (diff v f) :=
  (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem TestFunction.diff (h : TestFunction f) (v : Angle) :
    TestFunction (YoungRuns1a.diff v f) := by
  refine ⟨diff_smooth h.smooth _,fun θ hθ => ?_⟩
  have he : f =ᶠ[𝓝 θ] fun _ => (0:ℂ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hθ)] with x hx
    exact h.vanishes x hx
  rw [YoungRuns1a.diff, he.fderiv_eq]
  simp

theorem TestFunction.mul (h : TestFunction f) (hg : ContDiff ℝ ∞ g) :
    TestFunction (fun θ => f θ * g θ) :=
  ⟨h.smooth.mul hg,fun θ hθ => by rw [h.vanishes _ hθ, zero_mul]⟩

theorem TestFunction.off_tile (h : TestFunction f) {θ : Angle} (hθ : θ ∉ tile) :
    f θ = 0 := by
  apply h.vanishes
  by_contra! he
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_le, abs_le] at he
  exact hθ ⟨⟨by linarith [he.1.1],by linarith [he.1.2]⟩,⟨by linarith [he.2.1],by linarith [he.2.2]⟩⟩

theorem TestFunction.integrable (h : TestFunction f) : Integrable f volume := by
  have hf := integrable_torus h.smooth.continuous
  rw [torus_eq] at hf
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero hf (fun _ hθ => h.off_tile hθ)

theorem TestFunction.to_volume (h : TestFunction f) :
    (∫ θ, f θ ∂torus) = ∫ θ, f θ := by
  rw [torus_eq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hθ => h.off_tile hθ

def modal (f : ScalarField) (p : Point) := ∫ θ, f θ * mode p θ ∂torus

def exponent (p : Point) : Angle →L[ℝ] ℂ :=
  ((p.1:ℂ)*(2*Real.pi*Complex.I)) •
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  ((p.2:ℂ)*(2*Real.pi*Complex.I)) •
    Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem mode_exp (p : Point) : mode p = fun θ => Complex.exp (exponent p θ) := by
  funext θ
  rw [mode, phase, phase, ← Complex.exp_add]
  rfl

theorem diff_mode (v : Angle) (p : Point) (θ : Angle) :
    diff v (mode p) θ = exponent p v * mode p θ := by
  rw [diff, mode_exp, (exponent p).hasFDerivAt.cexp.fderiv,
    smul_apply, smul_eq_mul, mul_comm]

def dir₁ : Angle := ((2*Real.pi)⁻¹,0)
def dir₂ : Angle := (0,(2*Real.pi)⁻¹)

theorem exponent_first (p : Point) : ‖exponent p dir₁‖ = ‖p.1‖ := by
  have he : exponent p dir₁ = (p.1:ℂ)*Complex.I := by
    simp [exponent,dir₁]
    field_simp [Real.pi_ne_zero]
  rw [he, norm_mul, Complex.norm_I, mul_one]
  simp [Int.norm_eq_abs]

theorem exponent_second (p : Point) : ‖exponent p dir₂‖ = ‖p.2‖ := by
  have he : exponent p dir₂ = (p.2:ℂ)*Complex.I := by
    simp [exponent,dir₂]
    field_simp [Real.pi_ne_zero]
  rw [he, norm_mul, Complex.norm_I, mul_one]
  simp [Int.norm_eq_abs]

end
end YoungRuns1a
