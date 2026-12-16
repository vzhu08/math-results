import AstraLive.YoungRuns1a.SingularKernel

namespace YoungRuns1a
open Filter Set YoungRuns MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ρ a s : ℝ} {F : Local → E}

def chartNumerator (ρ a : ℝ) (F : Local → E) (p : Local) :=
  ((angularWall ρ p.2.2)^2 * jac ρ * cutoff a (chartPoint ρ p.2.1 p.2.2)) •
    F (p.1,chartPoint ρ p.2.1 p.2.2)

theorem chartNumerator_smooth (ρ a : ℝ) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (chartNumerator ρ a F) := by
  have hh : ContDiff ℝ ∞ (fun p : Local => chartPoint ρ p.2.1 p.2.2) :=
    (chart_smooth ρ).comp contDiff_snd
  exact ((((angularWall_smooth ρ).comp (contDiff_snd.comp contDiff_snd)).pow 2).mul
    contDiff_const |>.mul ((cutoff_smooth a).comp hh)).smul (hf.comp (contDiff_fst.prodMk hh))

theorem chartNumerator_lead [CompleteSpace E] (ρ : ℝ) (ha : 0 < a) (F : Local → E) :
    (∫ w in (0:ℝ)..1, chartNumerator ρ a F (0,0,w)) = (angularMass ρ * jac ρ) • F 0 := by
  have he (w : ℝ) : chartPoint ρ 0 w = 0 := by simp [chartPoint_eq]
  simp only [chartNumerator,he,cutoff_inner ha 0 (by simpa),mul_one,mul_smul]
  rw [intervalIntegral.integral_smul_const]
  rfl

theorem radial_weight (ρ a s r w : ℝ) (F : Local → E) :
    jac ρ • singularWeight a s (chartPoint ρ r w) • F (s,chartPoint ρ r w) =
    r^6 • (lambda s (chartPoint ρ r w))⁻¹ • chartNumerator ρ a F (s,r,w) := by
  simp only [chartNumerator,singularWeight,vand_chart,← Complex.coe_smul,← mul_smul,
    Complex.ofReal_mul,Complex.ofReal_pow]
  refine congrArg (fun c : ℂ => c • F (s,chartPoint ρ r w)) ?_
  ring

theorem Disk.singular_eq (h : Disk ρ a) (hs : s ∈ Icc 0 (1/2)) (hf : Continuous F) :
    singular a F s = integralG ρ (chartNumerator ρ a F) s := by
  let f (θ : Angle) := singularWeight a s θ • F (s,θ)
  have hc : Continuous f := (h.weight hs).smul (hf.comp (continuous_const.prodMk continuous_id))
  have hz (θ : Angle) (hθ : 2*a ≤ ‖θ‖) : f θ = 0 := by
    rw [show f θ = singularWeight a s θ • F (s,θ) by rfl,weight_outer h.pos s hθ,zero_smul]
  have ht (θ : Angle) (hθ : θ ∉ tile) : f θ = 0 :=
    hz _ (le_of_not_gt fun hh => hθ (tile_of_small (hh.trans h.small)))
  change (∫ θ, f θ ∂torus) = _
  rw [torus_eq,setIntegral_eq_integral_of_forall_compl_eq_zero ht,
    polar_integral h.circle.pos hc (fun _ hθ => hz _ (h.fits.trans hθ)),integralG]
  apply intervalIntegral.integral_congr
  intro r _
  unfold bothRays
  simp only [f,smul_add,radial_weight,Even.neg_pow (show Even (6:ℕ) by decide)]
  rw [← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro w _
  simp only [smul_add,← mul_smul,pow_succ' r 6]

theorem Disk.radial [CompleteSpace E] (h : Disk ρ a) (hf : ContDiff ℝ ∞ F) {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0:ℝ), U s = g s + singular a F s) :
    RadialInput U (polarCG ρ) 4 ((angularMass ρ * jac ρ) • F 0) := by
  rw [← chartNumerator_lead ρ h.pos F]
  apply h.circle.radialInput (chartNumerator_smooth _ _ hf) hg
  filter_upwards [he,Icc_mem_nhdsGE (by norm_num : (0:ℝ) < 1/2)] with s hs ht
  rw [hs,h.singular_eq ht hf.continuous]

def logConstant (ρ : ℝ) := (4^3 / (polarCG ρ)^4) * (angularMass ρ * jac ρ)

theorem logConstant_pos (h : 0 < ρ) : 0 < logConstant ρ := by
  have := polarCG_pos h
  have := angularMass_pos h
  have := jac_pos h
  unfold logConstant
  positivity

theorem Disk.expansion [CompleteSpace E] (h : Disk ρ a) (hf : ContDiff ℝ ∞ F)
    {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0:ℝ), U s = g s + singular a F s) :
    ∃ A B, SingleExpansion U A B ∧ (∀ i, i < 3 → B i = 0) ∧
      B 3 = logConstant ρ • F 0 ∧ A 0 = U 0 := by
  simpa only [logConstant,mul_smul] using
    (h.radial hf hg he).expansion (polarCG_pos h.circle.pos)

end
end YoungRuns1a
