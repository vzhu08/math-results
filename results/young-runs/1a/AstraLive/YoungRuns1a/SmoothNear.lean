import AstraLive.YoungRuns1a.SmoothPowers
import AstraLive.YoungRuns1a.Cutoff

namespace YoungRuns1a
open Filter Set
open scoped ContDiff Topology
noncomputable section

def localGate (r : ℝ) (q : Local) : ℝ :=
  cutoff r (q.1,0) * cutoff r q.2

theorem gate_norm (r : ℝ) (q : Local) : |localGate r q| ≤ 1 := by
  rw [localGate,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_abs _ _)).trans (cutoff_abs _ _)

theorem gate_smooth (r : ℝ) : ContDiff ℝ ∞ (localGate r) :=
  ((cutoff_smooth r).comp (contDiff_fst.prodMk contDiff_const)).mul
    ((cutoff_smooth r).comp contDiff_snd)

variable {r : ℝ} {q : Local}

theorem gate_inner (hr : 0 < r) (hq : ‖q‖ < r) : localGate r q = 1 := by
  rw [Prod.norm_def,max_lt_iff] at hq
  have ht : ‖(q.1,(0:ℝ))‖ < r := by rw [Prod.norm_def,norm_zero]; exact max_lt hq.1 hr
  rw [localGate,cutoff_inner hr _ ht,cutoff_inner hr _ hq.2,one_mul]

theorem gate_outer (hr : 0 < r) (hq : 2*r ≤ ‖q‖) : localGate r q = 0 := by
  rw [Prod.norm_def,le_max_iff] at hq
  unfold localGate
  rcases hq with h|h
  · rw [cutoff_outer hr (show 2*r ≤ ‖(q.1,(0:ℝ))‖ by
      rw [Prod.norm_def]; exact le_max_of_le_left h),zero_mul]
  · rw [cutoff_outer hr h,mul_zero]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Smooth on some neighborhood, with the neighborhood independent
of the derivative order. -/
def SmoothNear (f : Local → V) := ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ f q

theorem smooth_gate {f : Local → V} (hr : 0 < r)
    (h : ∀ q, ‖q‖ ≤ 2*r → ContDiffAt ℝ ∞ f q) :
    ContDiff ℝ ∞ (fun q => (localGate r q : ℂ) • f q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  rcases le_or_gt ‖q‖ (2*r) with hq | hq
  · exact (Complex.ofRealCLM.contDiff.comp (gate_smooth r)).contDiffAt.smul (h q hq)
  · apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0:V)))
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hq)] with x hx
    simp [gate_outer hr (le_of_lt hx)]

theorem Center.near {f : Local → ℂ} {c : ℂ} (h : Center f c) : SmoothNear f :=
  (h.smooth.eventually (by simp)).mono fun _ hh => hh.of_le (by simp)

theorem SmoothNear.congr {f g : Local → V} (h : SmoothNear f) (he : f =ᶠ[𝓝 0] g) :
    SmoothNear g := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with q hq h'
  exact hq.congr_of_eventuallyEq (Filter.EventuallyEq.symm h')

theorem SmoothNear.extend {f : Local → V} (h : SmoothNear f) :
    ∃ g : Local → V, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] f ∧
      ∀ q, f q = 0 → g q = 0 := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  have hr : 0 < ε/3 := by positivity
  refine ⟨_,smooth_gate (f := f) hr (fun q hq => hb (by rw [dist_zero_right]; linarith)),?_,
    fun q hq => by simp [hq]⟩
  filter_upwards [Metric.ball_mem_nhds (0:Local) hr] with q hq
  rw [Metric.mem_ball,dist_zero_right] at hq
  simp [gate_inner hr hq]

theorem SmoothNear.unit {f : Local → ℂ} (h : SmoothNear f)
    (hn : ∀ᶠ q in 𝓝 0, ‖f q‖ ≤ 1) :
    ∃ g : Local → ℂ, UnitField g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp (h.and hn)
  have hr : 0 < ε/3 := by positivity
  have hg := smooth_gate (f := f) hr fun q hq => (hb (by rw [dist_zero_right]; linarith)).1
  refine ⟨_,⟨hg,?_,?_⟩,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Local) (2*(ε/3)))
    intro q hq
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h'
    exact hq (by simp [gate_outer hr h'.le])
  · intro q
    rcases le_or_gt ‖q‖ (2*(ε/3)) with hq|hq
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (gate_norm _ _)).trans
        (hb (by rw [dist_zero_right]; linarith)).2
    · simp [gate_outer hr hq.le]
  · filter_upwards [Metric.ball_mem_nhds (0:Local) hr] with q hq
    rw [Metric.mem_ball,dist_zero_right] at hq
    simp [gate_inner hr hq]

theorem near_powers [CompleteSpace V] {f g : Local → ℂ} {v : Cell → V}
    (hf : SmoothNear f) (hg : SmoothNear g)
    (hn : ∀ᶠ q in 𝓝 0, ‖f q‖ ≤ 1) (hm : ∀ᶠ q in 𝓝 0, ‖g q‖ ≤ 1)
    (hv : AllMoments v) : SmoothNear (evalPowers f g v) := by
  obtain ⟨F,hF,hF'⟩ := hf.unit hn
  obtain ⟨G,hG,hG'⟩ := hg.unit hm
  have h : SmoothNear (evalPowers F G v) :=
    Eventually.of_forall fun _ => (smooth_powers hF hG hv).contDiffAt
  apply h.congr
  filter_upwards [hF',hG'] with q hf hg
  simp only [evalPowers,hf,hg]

end
end YoungRuns1a
