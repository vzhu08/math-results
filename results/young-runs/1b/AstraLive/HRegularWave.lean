import AstraLive.HTimeProfiles
import AstraLive.PeerRegularPart

/- H specialization of RegularWave. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter Set MeasureTheory
open scoped Topology ContDiff Classical
noncomputable section

variable {a s : ℝ} (H : Factors a)

def waveSum (m : ℕ) (s : ℝ) (y : rapidSpace) :=
  ∑ i : Band, cellSum m (timeCell H y i) s

theorem waveSum_smooth (h : Box a) (m : ℕ) (y : rapidSpace) :
    ContDiff ℝ ∞ (fun s => waveSum H m s y) :=
  ContDiff.sum (fun i _ => (timeCell_rapid H h y i).smooth_sum m)

theorem waveSum_weight (h : Box a) (m : ℕ) (s : ℝ) (y : rapidSpace) (x : Point) :
    (waveSum H m s y).val x = (radius x : ℂ)^m * (waveSum H 0 s y).val x := by
  rw [waveSum,waveSum,lp.coeFn_sum,lp.coeFn_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(timeCell_rapid H h y i).coord,(timeCell_rapid H h y i).coord,pow_zero,one_mul]

theorem waveSum_regular (h : Box a) (y : rapidSpace) :
    RegularPart (fun s => waveSum H 0 s y) :=
  fun m => ⟨_,waveSum_smooth H h m y,Eventually.of_forall fun s => waveSum_weight H h m s y⟩

theorem timeCell_sum (h : Box a) (hs : ‖s‖ < a) (y : rapidSpace) (p : Cell) :
    ∑ i : Band, timeCell H y i p s =
      coeffIntegral (localWave a s) (signal y.val) p := by
  have ha := h.admissible hs.le
  have hi (i : Band) : Integrable (fun θ => slice (bandFreq i.1) (depth i.2)
      (cutProfile a s i) p θ * signal y.val θ) torus :=
    integrable_torus ((((profiles_smooth ha.1 ha.2 i _).1.continuous).mul (mode_continuous _)).mul
      (signal_continuous y.property))
  simp only [timeCell_eq H h hs,coeffIntegral,← bands_cut,bands,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]

theorem waveSum_coord (h : Box a) (hs : ‖s‖ < a) (y : rapidSpace) (x : Point) :
    (waveSum H 0 s y).val x =
      fill (coeffIntegral (localWave a s) (signal y.val)) x := by
  rw [waveSum,lp.coeFn_sum,Finset.sum_apply]
  simp only [(timeCell_rapid H h y _).coord,pow_zero,one_mul,fill]
  by_cases hx : Quadrant x
  · simp only [hx,ite_true]
    exact timeCell_sum H h hs y _
  · simp [hx]

end
end YoungRuns1b
