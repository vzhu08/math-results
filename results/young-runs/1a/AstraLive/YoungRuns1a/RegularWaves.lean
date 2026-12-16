import AstraLive.YoungRuns1a.SmoothFamily

namespace YoungRuns1a
open Filter
open scoped ContDiff Topology ComplexConjugate
noncomputable section

theorem unit_ratio (i : Band) :
    UnitNear (fun q => waveRatio (radialT q.1) i q.2) :=
  ⟨(ratio_center i).near, regular_near.mono fun _ h =>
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
    filter_upwards [(amp_center i).near,(hx.mul hz).1] with q ha h
    exact ha.mul h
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

theorem mode_conj (p : Point) (θ : Angle) : conj (mode p θ) = (mode p θ)⁻¹ := by
  simpa only [zero_sub,mode_neg,mode_zero,one_mul] using (mode_sub 0 p θ).symm

theorem regular_alternant :
    Regular (fun p q => conj (alternant p q.2)) := by
  simp only [alternant,map_sum,map_mul]
  apply Regular.sum
  intro i
  let x (q : Local) := (turn i 0 q.2)⁻¹
  let z (q : Local) := turn i 2 q.2
  have hx : UnitNear x := unit_inverse_turn _ _
  have hz : UnitNear z := unit_turn _ _
  have ha : SmoothNear (fun q => conj (sign3 i) * (x q * z q)) := by
    filter_upwards [(hx.mul hz).1] with q h
    exact contDiffAt_const.mul h
  convert (hx.powers hz).scale ha using 1
  funext p q
  rw [mode_conj,← show bandFreq i p = strictFreq p i by rfl,strict_mode]
  simp only [x,z,pow_succ,mul_inv,← inv_pow,inv_inv]
  ring

theorem smooth_left :
    ∀ᶠ q in 𝓝 (0:Local), ∀ x : rapidSpace, ContDiffAt ℝ ∞ (leftWave x.val) q :=
  regular_wave.mono fun _ h x => (h _ (left_moments x.property)).2

theorem smooth_signal :
    ∀ᶠ q in 𝓝 (0:Local), ∀ x : rapidSpace,
      ContDiffAt ℝ ∞ (fun u : Local => signal x.val u.2) q :=
  regular_alternant.mono fun _ h x => (h _ (rapid_restrict x.property)).2

theorem left_wall (x : Lattice) (q : Local) (h : onWall q) : leftWave x q = 0 := by
  simp [leftWave,waveColumns,wave_collision _ h]

theorem signal_wall (x : Lattice) (q : Local) (h : onWall q) : signal x q.2 = 0 := by
  simp [signal,signalTerm,alternant_collision _ q.2 h]

end
end YoungRuns1a
