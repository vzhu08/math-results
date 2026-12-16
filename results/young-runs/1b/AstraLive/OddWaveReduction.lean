import AstraLive.OddCornerEnergy
import AstraLive.WaveNormalization

namespace YoungRuns
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Unnormalized data for the leading H wave and its defect. -/
structure HCorner (D : WaveData V) (embed : V →ₗ[ℂ] Lattice) : Prop where
  mass_eq : embed D.o = mass
  origin : D.h D.o = (cornerOriginH : ℂ)
  pairing : D.h D.e = (cornerPairingH : ℂ)
  tail : ∃ b, embed D.e = tailDifference b ∧ ‖b‖^2 ≤ cornerTailSqH

/-- The exact H reduction at the level of the two pre-inversion expansions.
The constant correction acts bijectively on the chosen space of test inputs.
No growth assumptions on its inverse on weighted spaces occur here. -/
theorem conjecture1b_of_wave_data {D : WaveData V} {embed : V →ₗ[ℂ] Lattice}
    {K : ℝ → V → Lattice} (r : D.RankOne)
    (h : D.Estimates embed (latticeTest embed) localKernelH K) (c : HCorner D embed) :
    Conjecture1b := by
  obtain ⟨b, he, hb⟩ := c.tail
  have hs := h.at_zero (D.preimage D.e)
  rw [localKernelH, sub_zero, r.right, he] at hs
  obtain ⟨ho, hp⟩ := H_corner_energy_tests b _ hb hs
  have ho' : D.h D.o - D.P 0 D.o (D.preimage D.e) ≠ 0 := by
    rw [c.origin, h.p_zero, latticeTest, c.mass_eq, flipTest_mass]
    exact ho
  have hp' : D.h D.e - D.P 0 D.e (D.preimage D.e) ≠ 0 := by
    rw [c.pairing, h.p_zero, latticeTest, he]
    exact hp
  exact conjecture1b_of_lattice_approximation (h.approximation r)
    (r.leading ho' hp') c.mass_eq

end
end YoungRuns
