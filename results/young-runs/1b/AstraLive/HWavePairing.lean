import AstraLive.HPositiveWave
import AstraLive.PeerWavePairing

/- H specialization of WavePairing. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def leftWave (x : Lattice) (q : Local) :=
  ∑' p, leftCoeff x p * waveColumns (radialT q.1) p q.2

variable {a s : ℝ}

theorem positive_pairing (h : Interior a s) (x y : rapidSpace) :
    test x.val (positiveWave a s y) =
      ∫ θ, (cutoff a θ : ℂ) * leftWave x.val (s,θ) * inputRatio s y.val θ ∂torus := by
  apply test_filled (positive_coord h y)
  let f (p : Cell) (θ : Angle) := leftCoeff x.val p * localWave a s p θ
  have hc (p : Cell) : Continuous (f p) :=
    continuous_const.mul (localWave_continuous h.ok.1 h.ok.2 _)
  have hb : Summable (fun p => ‖leftCoeff x.val p‖ * 36) := by
    simpa only [pow_zero,one_mul] using (left_moments x.property 0).mul_right 36
  have hd (p : Cell) (θ : Angle) : ‖f p θ‖ ≤ ‖leftCoeff x.val p‖ * 36 := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (localWave_uniform h.ok p θ) (norm_nonneg _)
  have he (θ : Angle) : ∑' p, f p θ = (cutoff a θ : ℂ) * leftWave x.val (s,θ) := by
    rw [leftWave,← tsum_mul_left]
    apply tsum_congr
    intro p
    unfold f localWave
    ring
  have hs := integrate_series hc hb hd (h.ratio y.property)
  simp only [he] at hs
  simpa only [f,mul_assoc,integral_const_mul,coeffIntegral] using hs

theorem candidate_pairing (h : Interior a s) (x y : rapidSpace) :
    test x.val (candidate a s y) = (scaleM a : ℂ) * test x.val y.val +
      ∫ θ, (cutoff a θ : ℂ) * leftWave x.val (s,θ) * (signal y.val θ / lambda s θ)
        ∂torus := by
  rw [candidate,map_add,map_smul,smul_eq_mul,positive_pairing h]
  rfl

end
end YoungRuns1b
