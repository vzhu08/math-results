import AstraLive.HSingularKernel

/- H specialization of SingularChart. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter Set MeasureTheory
open YoungRuns (integralH RadialInput polarCH angularSlopeH bothRays SingleExpansion polarCH_pos)
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ρ a s : ℝ} {F : Local → E}

theorem radial_weight (ρ a s r w : ℝ) (F : Local → E) :
    jac ρ • singularWeight a s (chartPoint ρ r w) • F (s,chartPoint ρ r w) =
    r^6 • (lambda s (chartPoint ρ r w))⁻¹ • chartNumerator ρ a F (s,r,w) := by
  simp only [chartNumerator,singularWeight,vand_chart,← Complex.coe_smul,← mul_smul,
    Complex.ofReal_mul,Complex.ofReal_pow]
  refine congrArg (fun c : ℂ => c • F (s,chartPoint ρ r w)) ?_
  ring

theorem Disk.singular_eq (h : Disk ρ a) (hs : s ∈ Icc 0 criticalH) (hf : Continuous F) :
    singular a F s = integralH (radians*ρ) (chartNumerator ρ a F) s := by
  let f (θ : Angle) := singularWeight a s θ • F (s,θ)
  have hc : Continuous f := (h.weight hs).smul (hf.comp (continuous_const.prodMk continuous_id))
  have hz (θ : Angle) (hθ : 2*a ≤ ‖θ‖) : f θ = 0 := by
    rw [show f θ = singularWeight a s θ • F (s,θ) by rfl,weight_outer h.pos s hθ,zero_smul]
  have ht (θ : Angle) (hθ : θ ∉ tile) : f θ = 0 :=
    hz _ (le_of_not_gt fun hh => hθ (tile_of_small (hh.trans h.small)))
  change (∫ θ, f θ ∂torus) = _
  rw [torus_eq,setIntegral_eq_integral_of_forall_compl_eq_zero ht,
    polar_integral h.radius hc (fun _ hθ => hz _ (h.fits.trans hθ)),integralH]
  apply intervalIntegral.integral_congr
  intro r _
  unfold bothRays
  simp only [f,smul_add,radial_weight,lambda_chart,Even.neg_pow (show Even (6:ℕ) by decide)]
  rw [← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro w _
  simp only [smul_add,← mul_smul,pow_succ' r 6]

theorem Disk.radial [CompleteSpace E] (h : Disk ρ a) (hf : ContDiff ℝ ∞ F) {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0:ℝ), U s = g s + singular a F s) :
    RadialInput U (polarCH (radians*ρ) ) angularSlopeH ((angularMass ρ * jac ρ) • F 0) := by
  rw [← chartNumerator_lead ρ h.pos F]
  apply h.circle.radialInput (chartNumerator_smooth _ _ hf) hg
  filter_upwards [he,Icc_mem_nhdsGE criticalH_positive] with s hs ht
  rw [hs,h.singular_eq ht hf.continuous]

def logConstant (ρ : ℝ) := (angularSlopeH^3 / (polarCH (radians*ρ))^4) * (angularMass ρ * jac ρ)

theorem logConstant_pos (h : 0 < ρ) : 0 < logConstant ρ := by
  have := polarCH_pos (mul_pos radians_pos h)
  have := YoungRuns.angularSlopeH_pos
  have := YoungRuns1a.angularMass_pos h
  have := jac_pos h
  unfold logConstant
  positivity

theorem Disk.expansion [CompleteSpace E] (h : Disk ρ a) (hf : ContDiff ℝ ∞ F)
    {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0:ℝ), U s = g s + singular a F s) :
    ∃ A B, SingleExpansion U A B ∧ (∀ i, i < 3 → B i = 0) ∧
      B 3 = logConstant ρ • F 0 ∧ A 0 = U 0 := by
  simpa only [logConstant,mul_smul] using
    (h.radial hf hg he).expansion (polarCH_pos h.circle.pos)

end
end YoungRuns1b
