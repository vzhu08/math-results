import AstraLive.YoungRuns1a.PolarGap

namespace YoungRuns1a
open Filter Set YoungRuns MeasureTheory
open scoped Topology ContDiff
noncomputable section

def angularWall (ρ w : ℝ) := wallProduct (bearing ρ 0 w) (bearing ρ 1 w)
def angularMass (ρ : ℝ) := ∫ w in (0:ℝ)..1, angularWall ρ w ^ 2

@[fun_prop] theorem angularWall_smooth (ρ : ℝ) : ContDiff ℝ ∞ (angularWall ρ) := by
  unfold angularWall wallProduct bearing
  fun_prop

theorem angularWall_half {ρ : ℝ} (hρ : 0 < ρ) : 0 < angularWall ρ (1/2) := by
  have ha : Real.pi * (1/2) = Real.pi/2 := by ring
  have h₀ : ray 0 (1/2) = 0 := by
    change Real.cos (Real.pi * (1/2)) = 0
    rw [ha, Real.cos_pi_div_two]
  have h₁ : ray 1 (1/2) = Real.sqrt 3 / 2 := by
    change (-Real.cos (Real.pi * (1/2)) + Real.sqrt 3 * Real.sin (Real.pi * (1/2)))/2 = _
    rw [ha, Real.cos_pi_div_two, Real.sin_pi_div_two, neg_zero, zero_add, mul_one]
  simp only [angularWall,wallProduct,bearing,h₀,h₁,mul_zero,zero_div,sub_zero,add_zero]
  positivity

theorem angularMass_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < angularMass ρ :=
  intervalIntegral.integral_pos zero_lt_one
    (((angularWall_smooth ρ).continuous.pow 2).continuousOn)
    (fun _ _ => sq_nonneg _) ⟨1/2,by norm_num, pow_pos (angularWall_half hρ) 2⟩

theorem vand_chart (ρ r w : ℝ) :
    vand (chartPoint ρ r w) = r^3 * angularWall ρ w := by
  rw [chartPoint_eq]
  simp only [vand,angularWall,wallProduct]
  ring

structure Disk (ρ a : ℝ) : Prop where
  circle : SmallCircleG ρ
  pos : 0 < a
  small : 2*a < 1/2
  fits : 2*a ≤ ρ/4

theorem disk_small :
    ∃ ρ : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), Disk ρ a := by
  obtain ⟨ρ,hρ⟩ := smallCircleG.exists
  refine ⟨ρ,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by have := hρ.pos; positivity : 0 < ρ/8),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with a h ha
  exact ⟨hρ,h.1,by linarith [ha.2],by linarith [h.2]⟩

def singularWeight (a s : ℝ) (θ : Angle) :=
  (cutoff a θ : ℂ) * (vand θ : ℂ)^2 / lambda s θ

variable {ρ a s : ℝ}

theorem weight_outer (ha : 0 < a) (s : ℝ) {θ : Angle} (hθ : 2*a ≤ ‖θ‖) :
    singularWeight a s θ = 0 := by simp [singularWeight,cutoff_outer ha hθ]

theorem Disk.weight (h : Disk ρ a) (hs : s ∈ Icc 0 (1/2)) :
    Continuous (singularWeight a s) := by
  have hc := Complex.continuous_ofReal.comp (cutoff_smooth a).continuous
  have hv : Continuous (fun θ => (vand θ : ℂ)) := by unfold vand wallProduct; fun_prop
  rcases hs.1.eq_or_lt with hz|hp
  · subst s
    apply continuous_iff_continuousAt.mpr
    intro θ
    rcases le_or_gt ‖θ‖ (2*a) with hθ|hθ
    · have he : singularWeight a 0 = fun u =>
          ((cutoff a u : ℂ) * (vand u : ℂ)) * quotientSymbol u := by
        funext u
        rw [singularWeight,quotientSymbol,sq,← mul_assoc,mul_div_assoc]
      rw [he]
      exact (hc.mul hv).continuousAt.mul
        (quotient_continuous (tile_of_small (hθ.trans_lt h.small)))
    · apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hθ)] with u hu
      exact (weight_outer h.pos 0 (le_of_lt hu)).symm
  · refine (hc.mul (hv.pow 2)).div (lambda_continuous hp.le hs.2) ?_
    intro θ he
    have hl := lambda_pos hp hs.2 θ
    rw [he,Complex.zero_re] at hl
    exact hp.not_ge hl

def singular {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : ℝ) (F : Local → E) (s : ℝ) :=
  ∫ θ, singularWeight a s θ • F (s,θ) ∂torus

end
end YoungRuns1a
