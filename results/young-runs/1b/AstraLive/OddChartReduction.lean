import AstraLive.OddWaveReduction
import AstraLive.WaveCharts

namespace YoungRuns

/-- A criterion with radial integrals, with no assumption of any
asymptotic expansion or of the absence of a differential equation. -/
theorem conjecture1b_of_charts {V : Type} [AddCommGroup V] [Module ℂ V]
    {embed : V →ₗ[ℂ] Lattice} {K : ℝ → V → Lattice} {o e : V} {h : V → ℂ}
    (ch : WaveCharts embed (latticeTest embed) localKernelH K o e h)
    (hm : embed o = mass) (ho : h o = (cornerOriginH : ℂ))
    (hg : h e = (cornerPairingH : ℂ))
    (ht : ∃ b, embed e = tailDifference b ∧ ‖b‖^2 ≤ cornerTailSqH) :
    Conjecture1b := by
  obtain ⟨D,r,est,rfl,rfl,rfl⟩ := ch.data
  exact conjecture1b_of_wave_data r est ⟨hm,ho,hg,ht⟩

end YoungRuns
