import AstraLive.HWavePairing
import AstraLive.PeerRegularWaves

/- H specialization of RegularWaves. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter
open scoped ContDiff Topology ComplexConjugate
noncomputable section

theorem unit_ratio (i : Band) :
    UnitNear (fun q => waveRatio (radialT q.1) i q.2) :=
  ⟨((ratio_center i).smooth.eventually (by simp)).mono (fun _ h => h.of_le le_top), regular_near.mono fun _ h =>
    (h i).2.2.2.trans (by norm_num)⟩

theorem regular_band (i : Band) :
    Regular (fun p q =>
      slice (bandFreq i.1) (depth i.2) (rawProfile (radialT q.1) i) p q.2) := by
  let x (q : Local) := turn i.1 0 q.2
  let z (q : Local) := (turn i.1 2 q.2)⁻¹
  let b (q : Local) := waveRatio (radialT q.1) i q.2
  let d (q : Local) := waveAmp (radialT q.1) i q.2 * (x q * z q)
  have hx : UnitNear x := unit_turn _ _
  have hz : UnitNear z := unit_inverse_turn _ _
  have hb : UnitNear b := unit_ratio _
  have hd : SmoothNear d := by
    filter_upwards [(amp_center i).smooth.eventually (by simp),(hx.mul hz).1] with q ha h
    exact (ha.of_le le_top).mul h
  by_cases h : i.2 = 0
  · convert (hx.powers hz).scale hd using 1
    funext p q
    simp only [slice,rawProfile,strict_mode,depth,h,ite_true,pow_zero,pow_succ,d,x,z]
    ring
  by_cases h' : i.2 = 1
  · convert ((hb.mul hx).powers hz).scale hd using 1
    funext p q
    simp only [slice,rawProfile,strict_mode,depth,h',one_ne_zero,ite_true,ite_false,pow_succ,d,b,x,z,mul_pow]
    ring
  · convert (hx.powers (hb.mul hz)).scale hd using 1
    funext p q
    simp only [slice,rawProfile,strict_mode,depth,h,h',ite_false,pow_succ,d,b,x,z,mul_pow]
    ring

theorem regular_wave :
    Regular (fun p q => waveColumns (radialT q.1) p q.2) := by
  simp only [← bands_wave,bands]
  exact Regular.sum regular_band

theorem smooth_left :
    ∀ᶠ q in 𝓝 (0:Local), ∀ x : rapidSpace, ContDiffAt ℝ ∞ (leftWave x.val) q :=
  regular_wave.mono fun _ h x => (h _ (left_moments x.property)).2

theorem left_wall (x : Lattice) (q : Local) (h : onWall q) : leftWave x q = 0 := by
  simp [leftWave,waveColumns,wave_vanish (radialT q.1) (show YoungRuns.Coincidence (X q.2) (Y q.2) (Z q.2) from h)]

end
end YoungRuns1b
