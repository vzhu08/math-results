import AstraLive.HFactors
import AstraLive.PeerTimeBand

/- H specialization of TimeProfiles. -/
namespace YoungRuns1b
open YoungRuns1a
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section

structure Box (a : ℝ) : Prop where
  pos : 0 < a
  small : 2*a ≤ 1/3
  profile : ∀ q : Local, ‖q‖ ≤ 4*a → ProfileRegular q

theorem box_small : ∀ᶠ a in 𝓝[>] (0:ℝ), Box a := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp regular_near
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ε/4),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/6)] with a ha h
  exact ⟨ha.1,by linarith [h.2],fun _ hq => hb (by rw [dist_zero_right]; linarith [ha.2])⟩

variable {a s : ℝ} (H : Factors a)

theorem Box.admissible (h : Box a) (hs : ‖s‖ ≤ a) : Admissible a s := by
  refine ⟨h.pos,fun θ hθ => h.profile _ ?_⟩
  rw [Prod.norm_def,max_le_iff]
  constructor <;> linarith [h.pos]

def timeAmp (y : rapidSpace) (i : Band) (q : Local) :=
  (localGate a q : ℂ) * waveAmp (radialT q.1) i q.2 *
    ((vand q.2 : ℂ) * H.right y q)

def timeRatio (a : ℝ) (i : Band) (q : Local) :=
  (localGate (2*a) q : ℂ) * waveRatio (radialT q.1) i q.2

theorem timeAmp_test (h : Box a) (y : rapidSpace) (i : Band) : TimeTest (timeAmp H y i) := by
  have hf := smooth_gate (f := fun q => waveAmp (radialT q.1) i q.2) h.pos
    (fun q hq => (h.profile q (by linarith [h.pos]) i).1.of_le (by simp))
  have hv : ContDiff ℝ ∞ (fun q : Local => (vand q.2 : ℂ)) := by
    have ht : ContDiff ℝ ∞ (fun q : Local => vand q.2) := by
      unfold vand YoungRuns.wallProduct
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp ht
  refine ⟨hf.mul (hv.mul (H.sr y)),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Local) (2*a))
    intro q hq
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hh
    exact hq (by simp [timeAmp,gate_outer h.pos hh.le])
  · intro q hq
    have he : 2*a ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_of_le_right (h.small.trans hq.le)
    simp [timeAmp,gate_outer h.pos he]

theorem timeRatio_smooth (h : Box a) (i : Band) : ContDiff ℝ ∞ (timeRatio a i) :=
  smooth_gate (f := fun q => waveRatio (radialT q.1) i q.2)
    (mul_pos (by norm_num) h.pos)
    (fun q hq => (h.profile q (by linarith) i).2.1.of_le (by simp))

theorem timeRatio_bound (h : Box a) (i : Band) (q : Local) : ‖timeRatio a i q‖ ≤ 3/4 := by
  rcases le_total ‖q‖ (4*a) with hq|hq
  · rw [timeRatio,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gate_norm _ _)).trans
      (h.profile q hq i).2.2.2
  · have he : 0 < 2*a := mul_pos (by norm_num) h.pos
    norm_num [timeRatio,gate_outer he (show 2*(2*a) ≤ ‖q‖ by linarith)]

def timeCell (y : rapidSpace) (i : Band) (p : Cell) :=
  modeTerm (timeAmp H y i) (timeRatio a i) (depth i.2 p) (bandFreq i.1 p)

theorem timeCell_rapid (h : Box a) (y : rapidSpace) (i : Band) : RapidCells (timeCell H y i) :=
  modeTerm_rapid (timeAmp_test H h y i) (timeRatio_smooth h i) (timeRatio_bound h i) i

theorem timeCell_eq (h : Box a) (hs : ‖s‖ < a) (y : rapidSpace) (i : Band) (p : Cell) :
    timeCell H y i p s = ∫ θ, slice (bandFreq i.1) (depth i.2)
      (cutProfile a s i) p θ * signal y.val θ ∂torus := by
  have hx : ‖(s,(0:ℝ))‖ < a := by rw [Prod.norm_def,norm_zero]; exact max_lt hs h.pos
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  rcases lt_or_ge ‖θ‖ (2*a) with hθ|hθ
  · have hq : ‖(s,θ)‖ < 2*a := by rw [Prod.norm_def]; exact max_lt (by linarith [h.pos]) hθ
    simp only [slice,cutProfile,envelope,atTime,timeAmp,timeRatio,gate_inner
      (mul_pos (by norm_num : (0:ℝ) < 2) h.pos) hq,H.hr s hs.le θ hθ.le y,one_mul,Complex.ofReal_one]
    simp only [localGate,cutoff_inner h.pos _ hx,one_mul]
    ring
  · simp [slice,cutProfile,envelope,atTime,timeAmp,localGate,cutoff_outer h.pos hθ]

end
end YoungRuns1b
