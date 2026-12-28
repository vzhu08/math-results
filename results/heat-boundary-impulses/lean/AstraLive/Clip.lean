import AstraLive.Base
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

theorem no_mass_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {c : ℝ}
    (hl : Tendsto (fun h : ℝ => (μ (Icc 0 h)).toReal / h) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    μ {0} = 0 := by
  have hm := hl.mul (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
    (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id))
  rw [mul_zero] at hm
  have hle : (μ {0}).toReal ≤ 0 := by
    apply ge_of_tendsto hm
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    change _ ≤ (μ (Icc 0 h)).toReal / h * h
    rw [div_mul_cancel₀ _ hh.ne']
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (singleton_subset_iff.mpr ⟨le_rfl,hh.le⟩))
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

def clip (x : ℝ) := min (max x 0) 1

theorem clip_cont : Continuous clip := (continuous_id.max continuous_const).min continuous_const

theorem clip_bound (x : ℝ) : ‖clip x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, clip, abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
  exact min_le_right _ _

theorem clip_int {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (h : AEStronglyMeasurable f μ) : Integrable (clip ∘ f) μ :=
  (integrable_const (1 : ℝ)).mono' (clip_cont.comp_aestronglyMeasurable h)
    (ae_of_all μ fun _ => clip_bound _)

theorem clip_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℕ → ℝ → ℝ} {Q : ℝ → ℝ}
    (hi : ∀ k, Integrable (p k) μ)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun k => p k s) atTop (𝓝 (Q s))) :
    Tendsto (fun k => ∫ s, clip (p k s) ∂μ) atTop (𝓝 (∫ s, clip (Q s) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (clip_int (hi k).aestronglyMeasurable).aestronglyMeasurable) (integrable_const _)
  · exact fun _ => ae_of_all μ fun _ => clip_bound _
  · filter_upwards [hl] with s hs
    exact (clip_cont.tendsto _).comp hs

theorem clip_le {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ → ℝ}
    (hi : Integrable p μ) {D : ℝ} (hd : 0 ≤ D) (hl : ∀ᵐ s ∂μ, 0 ≤ p s + D) :
    (∫ s, clip (p s) ∂μ) ≤ (∫ s, p s ∂μ) + μ.real univ * D := by
  have h := integral_mono_ae (clip_int hi.aestronglyMeasurable)
    (hi.add (integrable_const D)) (by
      filter_upwards [hl] with s hs
      exact le_trans (min_le_left _ _) (max_le (le_add_of_nonneg_right hd) hs))
  simpa only [Function.comp_def, Pi.add_def, integral_add hi (integrable_const D), integral_const,
    smul_eq_mul] using h

theorem clip_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {Q : ℝ → ℝ}
    (hm : AEStronglyMeasurable Q μ) (hp : ∀ᵐ s ∂μ, 0 ≤ Q s)
    (hz : (∫ s, clip (Q s) ∂μ) ≤ 0) : ∀ᵐ s ∂μ, Q s = 0 := by
  have hn : 0 ≤ᵐ[μ] (clip ∘ Q) := ae_of_all μ fun _ =>
    le_min (le_max_right _ _) zero_le_one
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn (clip_int hm)).mp
    (le_antisymm hz (integral_nonneg_of_ae hn))
  filter_upwards [ha, hp] with s hs h
  change min (max (Q s) 0) 1 = 0 at hs
  rw [max_eq_left h] at hs
  exact le_antisymm (le_of_not_gt fun h' => (lt_min h' one_pos).ne hs.symm) h

end HeatBoundary
