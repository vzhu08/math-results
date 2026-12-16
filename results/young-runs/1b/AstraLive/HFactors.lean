import AstraLive.HRegularWaves
import AstraLive.PeerFactors
import AstraLive.HFourierLift

/- H specialization of Factors. -/
namespace YoungRuns1b
open YoungRuns1a
open Set Filter
open scoped Topology ContDiff
noncomputable section

structure Factors (a : ℝ) where
  left : rapidSpace → Local → ℂ
  right : rapidSpace → Local → ℂ
  tail : Local → Lattice
  sl : ∀ x, ContDiff ℝ ∞ (left x)
  sr : ∀ x, ContDiff ℝ ∞ (right x)
  st : ContDiff ℝ ∞ tail
  hl : ∀ s : ℝ, ‖s‖ ≤ a → ∀ θ, ‖θ‖ ≤ 2*a → ∀ x : rapidSpace,
    leftWave x.val (s,θ) = (vand θ : ℂ) * left x (s,θ)
  hr : ∀ s : ℝ, ‖s‖ ≤ a → ∀ θ, ‖θ‖ ≤ 2*a → ∀ y : rapidSpace,
    signal y.val θ = (vand θ : ℂ) * right y (s,θ)
  ht : ∀ s : ℝ, ‖s‖ ≤ a → ∀ θ, ‖θ‖ ≤ 2*a →
    Lifted 0 (tilt (residue (s,θ))) (vand θ • tail (s,θ))

theorem factors_small : ∀ᶠ a in 𝓝[>] (0:ℝ), Nonempty (Factors a) := by
  obtain ⟨A,ha,hA⟩ := uniform_division (fun x : rapidSpace => leftWave x.val)
    smooth_left (fun x => left_wall x.val)
  obtain ⟨B,hb,hB⟩ := uniform_division (fun (y : rapidSpace) (q : Local) => signal y.val q.2)
    smooth_signal (fun y => signal_wall y.val)
  obtain ⟨T,ht,hT⟩ := residue_quotient
  filter_upwards [local_box hA,local_box hB,local_box hT] with a hu hv hw
  exact ⟨A,B,T,ha,hb,ht,hu,hv,hw⟩

end
end YoungRuns1b
