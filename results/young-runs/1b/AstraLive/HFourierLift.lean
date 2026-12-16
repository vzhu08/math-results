import AstraLive.HAmplitude
import AstraLive.PeerWallDivision

/-! One analytic Hilbert space lift controls every polynomial moment.
The angular coordinates are Fourier turns on the fundamental square. -/
noncomputable section
namespace YoungRuns1b
open Filter Topology YoungRuns1a
open scoped ContDiff Classical

def residue (q : Local) :=
  residual (radialT q.1) (X q.2) (Y q.2) (Z q.2)

def tilted (q : Local) :=
  YoungRuns.liftResidual (4/3) (radialT q.1) (X q.2) (Y q.2) (Z q.2)

theorem tilt_smooth : SmoothNear tilted := by
  have h : ContDiffAt ℝ ω tilted 0 :=
    radial_center.upResidual (angle_center .xyz 0) (angle_center .xyz 1)
      (angle_center .xyz 2) (by norm_num)
  exact (h.eventually (by simp)).mono fun _ h => h.of_le le_top

theorem tilt_lift : ∀ᶠ q in 𝓝 (0:Local), YoungRuns.LiftQ (4/3) (tilted q) (residue q) :=
  radial_center.upRepresents (angle_center .xyz 0) (angle_center .xyz 1)
    (angle_center .xyz 2) (by norm_num)

theorem lifted_of_liftQ {u : Lattice} {f : FieldQ} (h : YoungRuns.LiftQ (4/3) u f) :
    Lifted 0 (tilt f) u := by
  unfold Lifted
  funext x
  by_cases hx : Quadrant x
  · rw [← lift_lower hx,fill_lift]
    simp only [weightedField,pow_zero,one_mul,tilt,liftCell,h.inside]
  · rw [fill,ite_eq_right hx,h.outside x hx]

theorem residue_quotient :
    ∃ g : Local → Lattice, ContDiff ℝ ∞ g ∧
      ∀ᶠ q in 𝓝 0, Lifted 0 (tilt (residue q)) (vand q.2 • g q) := by
  have hz : ∀ᶠ q in 𝓝 (0:Local), onWall q → tilted q = 0 := by
    filter_upwards [tilt_lift] with q h hw
    exact h.zero (residual_vanish _ hw)
  obtain ⟨g,hg,he⟩ := divide_walls tilt_smooth hz
  refine ⟨g,hg,?_⟩
  filter_upwards [tilt_lift,he] with q h hq
  exact (congrArg (Lifted 0 (tilt (residue q))) hq).mp (lifted_of_liftQ h)

end YoungRuns1b
