import AstraLive.HAmplitude

/- H specialization of CutProfiles. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter
open scoped Topology ContDiff
noncomputable section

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

def cutProfile (a s : ℝ) : Profile := fun i n θ =>
  (cutoff a θ : ℂ) * (waveAmp (radialT s) i θ * waveRatio (radialT s) i θ ^ n)

def errorProfile (a s : ℝ) : Profile := fun i n θ =>
  (cutoff a θ : ℂ) * ((waveAmp (radialT s) i θ - baseAmp i) *
    waveRatio (radialT s) i θ ^ n)

def localWave (a s : ℝ) : Columns :=
  fun p θ => (cutoff a θ : ℂ) * waveColumns (radialT s) p θ

theorem bands_cut (a s : ℝ) : bands (cutProfile a s) = localWave a s := by
  funext p θ
  simp only [localWave, ← bands_wave, bands, slice, cutProfile, rawProfile,
    Finset.mul_sum, mul_assoc]

theorem bands_error (a s : ℝ) :
    bands (errorProfile a s) = localWave a s - cutColumn (cutoff a) := by
  funext p θ
  have he (i : Band) (n : ℕ) : errorProfile a s i n θ = cutProfile a s i n θ -
      (cutoff a θ : ℂ) * (baseAmp i * waveRatio (radialT s) i θ ^ n) := by
    simp [errorProfile, cutProfile, sub_mul, mul_sub]
  rw [← bands_cut]
  simp only [bands, slice, he, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]
  congr 1
  rw [Fintype.sum_prod_type, cutColumn, alternant, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [Fin.sum_univ_three, baseAmp, depth, bandFreq, mul_assoc]

variable {a s : ℝ} (ha : 0 < a)
    (hr : ∀ θ, ‖θ‖ ≤ 2*a → ProfileRegular (s,θ))

include ha hr in
theorem profiles_smooth (i : Band) (n : ℕ) :
    ContDiff ℝ ∞ (cutProfile a s i n) ∧ ContDiff ℝ ∞ (errorProfile a s i n) := by
  have hg (θ : Angle) (hθ : ‖θ‖ ≤ 2*a) :
      ContDiffAt ℝ ∞ (waveAmp (radialT s) i) θ ∧
      ContDiffAt ℝ ∞ (waveRatio (radialT s) i) θ := by
    have hi : ContDiffAt ℝ ω (fun u : Angle => (s,u)) θ := by fun_prop
    exact ⟨((hr θ hθ i).1.comp θ hi).of_le (by simp),
      ((hr θ hθ i).2.1.comp θ hi).of_le (by simp)⟩
  exact ⟨smooth_cut ha (fun θ hθ => (hg θ hθ).1.mul ((hg θ hθ).2.pow n)),
    smooth_cut ha (fun θ hθ => ((hg θ hθ).1.sub contDiffAt_const).mul ((hg θ hθ).2.pow n))⟩

include ha hr in
theorem profiles_decay (i : Band) (n : ℕ) (θ : Angle) :
    ‖cutProfile a s i n θ‖ ≤ 2 * (3/4)^n ∧
      ‖errorProfile a s i n θ‖ ≤ (1/128) * (3/4)^n := by
  rcases le_total ‖θ‖ (2*a) with h|h
  · obtain ⟨h₁,h₂⟩ := (hr θ h i).2.2
    have hb : ‖baseAmp i‖ ≤ 1 := by unfold baseAmp; split <;> simp [sign3_norm]
    have hu : ‖waveAmp (radialT s) i θ‖ ≤ 2 := by
      change ‖waveAmp (radialT s) i θ - baseAmp i‖ ≤ _ at h₁
      linarith [norm_sub_norm_le (waveAmp (radialT s) i θ) (baseAmp i)]
    have hv := pow_le_pow_left₀ (norm_nonneg _) h₂ n
    simp only [cutProfile, errorProfile, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    constructor <;> refine (mul_le_of_le_one_left (by positivity) (cutoff_abs a θ)).trans ?_
    · exact mul_le_mul hu hv (by positivity) (by norm_num)
    · exact mul_le_mul h₁ hv (by positivity) (by norm_num)
  · rw [cutProfile, errorProfile, cutoff_outer ha h, Complex.ofReal_zero, zero_mul,
      zero_mul, norm_zero]
    constructor <;> positivity

include ha hr in
theorem localWave_continuous (p : Cell) : Continuous (localWave a s p) := by
  rw [← bands_cut]
  exact bands_continuous (fun i n => (profiles_smooth ha hr i n).1.continuous) _

include ha hr in
theorem localWave_bound : ColumnBound (localWave a s) (18^2*(4*2^2)) := by
  rw [← bands_cut]
  exact bands_bound (fun i n => (profiles_smooth ha hr i n).1.continuous)
    fun i n θ => (profiles_decay ha hr i n θ).1

include ha hr in
theorem error_bound : ColumnBound (localWave a s - cutColumn (cutoff a)) (1/6) := by
  rw [← bands_error]
  exact bands_small (fun i n => (profiles_smooth ha hr i n).2.continuous)
    fun i n θ => (profiles_decay ha hr i n θ).2

end
end YoungRuns1b
