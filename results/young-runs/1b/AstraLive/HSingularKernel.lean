import AstraLive.HSymbolGap
import AstraLive.PeerSingularChart

/- H specialization of SingularKernel. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

def radians : ℝ := 2*Real.pi

theorem radians_pos : 0 < radians := by unfold radians; positivity

theorem phase_eq (x : ℝ) : phase 1 x = YoungRuns.phase (radians*x) := by
  unfold phase YoungRuns.phase radians
  push_cast
  congr 1
  ring

/-- The torus uses turns and stores the first and third angles.
The signed polar parameterization uses radians and sums all three. -/
theorem lambda_chart (ρ s r w : ℝ) :
    lambda s (chartPoint ρ r w) = YoungRuns.angularLambdaH (radians*ρ) s r w := by
  have he (i : Fin 3) : radians * (r * bearing ρ i w) =
      r * YoungRuns.bearing (radians*ρ) i w := by
    change radians * (r * (ρ * ray i w)) = r * (radians * ρ * ray i w)
    ring
  have hb : -(r * bearing ρ 0 w) - r * bearing ρ 1 w = r * bearing ρ 2 w := by
    have hh := bearing_sum ρ w
    rw [Fin.sum_univ_three] at hh
    linear_combination -r * hh
  rw [chartPoint_eq,lambda,symbol,X_formula,Y_formula,Z_formula,hb,
    phase_eq,phase_eq,phase_eq,he,he,he,YoungRuns.angularLambdaH,Fin.sum_univ_three]
  rw [add_right_comm]
  rfl

structure Disk (ρ a : ℝ) : Prop where
  radius : 0 < ρ
  circle : YoungRuns.SmallCircleH (radians*ρ)
  pos : 0 < a
  small : 2*a < 1/2
  fits : 2*a ≤ ρ/4

theorem disk_small :
    ∃ ρ : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), Disk ρ a := by
  obtain ⟨r,hr⟩ := YoungRuns.smallCircleH.exists
  let ρ := r/radians
  have hρ := div_pos hr.pos radians_pos
  have he : radians * ρ = r := mul_div_cancel₀ _ radians_pos.ne'
  refine ⟨ρ,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by unfold ρ; positivity : 0 < ρ/8),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with a h ha
  exact ⟨hρ,he.symm ▸ hr,h.1,by linarith [ha.2],by linarith [h.2]⟩

def singularWeight (a s : ℝ) (θ : Angle) :=
  (cutoff a θ : ℂ) * (vand θ : ℂ)^2 / lambda s θ

variable {ρ a s : ℝ}

theorem weight_outer (ha : 0 < a) (s : ℝ) {θ : Angle} (hθ : 2*a ≤ ‖θ‖) :
    singularWeight a s θ = 0 := by simp [singularWeight,cutoff_outer ha hθ]

theorem Disk.weight (h : Disk ρ a) (hs : s ∈ Icc 0 criticalH) :
    Continuous (singularWeight a s) := by
  have hc := Complex.continuous_ofReal.comp (cutoff_smooth a).continuous
  have hv : Continuous (fun θ => (vand θ : ℂ)) := by unfold vand YoungRuns.wallProduct; fun_prop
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
end YoungRuns1b
