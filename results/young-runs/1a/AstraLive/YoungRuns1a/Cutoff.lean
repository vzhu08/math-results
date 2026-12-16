import AstraLive.YoungRuns1a.Amplitude
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace YoungRuns1a
open Filter Set
open scoped Topology ContDiff
noncomputable section

def cutoff (a : ℝ) (θ : Angle) :=
  Real.smoothTransition ((4*a^2 - (θ.1^2 + θ.2^2))/(2*a^2))

theorem cutoff_smooth (a : ℝ) : ContDiff ℝ ∞ (cutoff a) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div_const _)

theorem cutoff_nonneg (a : ℝ) (θ : Angle) : 0 ≤ cutoff a θ :=
  Real.smoothTransition.nonneg _

theorem cutoff_abs (a : ℝ) (θ : Angle) : |cutoff a θ| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_nonneg _ _)]
  exact Real.smoothTransition.le_one _

variable {a : ℝ} {θ : Angle}

theorem cutoff_inner (ha : 0 < a) (θ : Angle) (h : ‖θ‖ < a) : cutoff a θ = 1 := by
  rw [Prod.norm_def, max_lt_iff] at h
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h.1.le 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h.2.le 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem cutoff_outer (ha : 0 < a) (h : 2*a ≤ ‖θ‖) : cutoff a θ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [Prod.norm_def, le_max_iff] at h
  rcases h with h | h <;>
    have he := pow_le_pow_left₀ (by positivity) h 2 <;>
    rw [Real.norm_eq_abs, sq_abs] at he <;> nlinarith [sq_nonneg θ.1, sq_nonneg θ.2]

theorem smooth_cut (ha : 0 < a) {f : Angle → ℂ}
    (hf : ∀ θ, ‖θ‖ ≤ 2*a → ContDiffAt ℝ ∞ f θ) :
    ContDiff ℝ ∞ (fun θ => (cutoff a θ : ℂ) * f θ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases le_or_gt ‖x‖ (2*a) with h|h
  · exact (Complex.ofRealCLM.contDiff.comp (cutoff_smooth a)).contDiffAt.mul (hf x h)
  · apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0:ℂ)))
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with θ hθ
    simp [cutoff_outer ha (le_of_lt hθ)]

abbrev Local := ℝ × Angle

def ProfileRegular (q : Local) : Prop := ∀ i : Band,
  ContDiffAt ℝ ω (fun u : Local => waveAmp (radialT u.1) i u.2) q ∧
  ContDiffAt ℝ ω (fun u : Local => waveRatio (radialT u.1) i u.2) q ∧
  ‖waveAmp (radialT q.1) i q.2 - baseAmp i‖ ≤ 1/128 ∧
  ‖waveRatio (radialT q.1) i q.2‖ ≤ 3/4

theorem regular_near : ∀ᶠ q : Local in 𝓝 0, ProfileRegular q := by
  unfold ProfileRegular
  apply eventually_all.mpr
  intro i
  have h₁ := (amp_center i).smooth
  have h₂ := (ratio_center i).smooth
  have hε := (h₁.continuousAt.tendsto.sub (tendsto_const_nhds (x := baseAmp i))).norm
  have hr := h₂.continuousAt.tendsto.norm
  rw [(amp_center i).value, sub_self, norm_zero] at hε
  rw [(ratio_center i).value] at hr
  filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp),
    hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    hr.eventually (gt_mem_nhds (ratio_small i.2))] with q hf hg he hr'
  exact ⟨hf,hg,le_of_lt he,le_of_lt hr'⟩

theorem local_box {P : Local → Prop} (h : ∀ᶠ q in 𝓝 0, P q) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℝ, ‖s‖ ≤ a → ∀ θ : Angle, ‖θ‖ ≤ 2*a → P (s,θ) := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ε / 2)] with a ha
  intro s hs θ hθ
  apply hb
  rw [dist_zero_right, Prod.norm_def, max_lt_iff]
  constructor <;> linarith [ha.2]

end
end YoungRuns1a
