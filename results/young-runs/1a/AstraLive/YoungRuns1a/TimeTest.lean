import AstraLive.YoungRuns1a.Smoothing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace YoungRuns1a
open Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

abbrev Varying := Local → ℂ

def atTime (F : Varying) (s : ℝ) : ScalarField := fun θ => F (s,θ)
def directional (v : Local) (F : Varying) (q : Local) := fderiv ℝ F q v

structure TimeTest (F : Varying) : Prop where
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F
  vanishes : ∀ q, 1/3 < ‖q.2‖ → F q = 0

variable {F B : Varying}

theorem atTime_smooth (h : ContDiff ℝ ∞ F) (s : ℝ) : ContDiff ℝ ∞ (atTime F s) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem directional_smooth (h : ContDiff ℝ ∞ F) (v : Local) :
    ContDiff ℝ ∞ (directional v F) :=
  (h.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem TimeTest.at (h : TimeTest F) (s : ℝ) : TestFunction (atTime F s) :=
  ⟨atTime_smooth h.smooth _,fun θ => h.vanishes (s,θ)⟩

theorem TimeTest.diff (h : TimeTest F) (v : Local) : TimeTest (directional v F) := by
  refine ⟨directional_smooth h.smooth _,(h.compact.fderiv ℝ).comp_left
    (g := fun T : Local →L[ℝ] ℂ => T v) rfl,fun q hq => ?_⟩
  have he : F =ᶠ[𝓝 q] fun _ => (0:ℂ) := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hq)] with z hz
    exact h.vanishes z hz
  rw [directional,he.fderiv_eq]
  simp

theorem TimeTest.mul (h : TimeTest F) (hb : ContDiff ℝ ∞ B) :
    TimeTest (fun q => F q * B q) :=
  ⟨h.smooth.mul hb,h.compact.mul_right,fun q hq => by rw [h.vanishes q hq,zero_mul]⟩

theorem angle_directional (h : ContDiff ℝ ∞ F) (v : Angle) (s : ℝ) :
    diff v (atTime F s) = atTime (directional (0,v) F) s := by
  funext θ
  have hd := ((h.differentiable (by simp) (s,θ)).hasFDerivAt.comp θ
    ((hasFDerivAt_const (𝕜 := ℝ) s θ).prodMk (hasFDerivAt_id (𝕜 := ℝ) θ))).fderiv
  change fderiv ℝ (F ∘ fun u => (s,u)) θ v = _
  rw [hd]
  rfl

theorem time_directional (h : ContDiff ℝ ∞ F) (s : ℝ) (θ : Angle) :
    HasDerivAt (fun t => F (t,θ)) (directional (1,0) F (s,θ)) s :=
  ((h.differentiable (by simp) (s,θ)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s θ))

theorem tile_subset : tile ⊆ Icc ((-(1/2),-(1/2)):Angle) (1/2,1/2) :=
  fun _ h => ⟨⟨h.1.1.le,h.2.1.le⟩,h.1.2,h.2.2⟩

theorem tile_finite : volume tile ≠ ⊤ :=
  ((measure_mono tile_subset).trans_lt isCompact_Icc.measure_lt_top).ne

theorem time_integral_smooth (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun s => ∫ θ, F (s,θ) ∂torus) := by
  rw [torus_eq]
  exact ContDiff.parametric_integral (f := fun s θ => F (s,θ))
    isCompact_Icc tile_subset tile_finite h

theorem time_integral_deriv (h : ContDiff ℝ ∞ F) (s : ℝ) :
    deriv (fun t => ∫ θ, F (t,θ) ∂torus) s = ∫ θ, directional (1,0) F (s,θ) ∂torus := by
  rw [torus_eq]
  have hh := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (x₀ := s) (f := fun t θ => F (t,θ))
    univ_mem isCompact_Icc tile_finite tile_subset (h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn
  have hc : Continuous (fun θ => fderiv ℝ (fun t => F (t,θ)) s) := by
    have hf : ContDiff ℝ ∞ (Function.uncurry (fun θ t => F (t,θ))) :=
      h.comp (contDiff_snd.prodMk contDiff_fst)
    exact (hf.fderiv contDiff_const (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuous
  have hi := integrable_torus hc
  rw [torus_eq] at hi
  rw [hh.hasDerivAt.deriv, ContinuousLinearMap.integral_apply hi]
  exact integral_congr_ae (Eventually.of_forall fun θ => (time_directional h s θ).deriv)

end
end YoungRuns1a
