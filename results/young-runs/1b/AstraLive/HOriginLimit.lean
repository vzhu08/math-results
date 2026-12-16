import AstraLive.HJetOrigin
import AstraLive.OddWallExtension

/-! The actual H reflected wave at (0,0) has the nonzero cubic limit
specified in the challenge. No operator assumptions enter this limit. -/
noncomputable section
namespace YoungRuns
open Filter Topology
open scoped ContDiff

theorem Center.hPacket {x y z : AngularPoint → ℂ} (hx : Center x 1) (hy : Center y 1)
    (hz : Center z 1) :
    Center (fun p => packet (chartT p) (x p) (y p) (z p) 0 0)
      (packet criticalH 1 1 1 0 0) := by
  have a := chartT_center.first hx hy
  have b := chartT_center.first hx hz
  have c := chartT_center.first hy hz
  have r := ((a.mul b).mul c).sub (((chartT_center.first hy hx).mul c).mul b)
  have i := ((chartT_center.crossing hx hy).mul b).mul c
  have j := (a.mul b).mul (chartT_center.crossing hy hz)
  simp only [packet, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, plane,
    pow_zero, mul_one]
  exact (r.add i).add j

theorem origin_wall_extension :
    ∃ F, WallZeros F ∧ ∀ᶠ p in 𝓝 0, F p = chartWave p 0 0 := by
  have ha := chartX_center.hPacket chartY_center chartZ_center
  have hb := chartY_center.hPacket chartZ_center chartX_center
  have hc := chartZ_center.hPacket chartX_center chartY_center
  let f (p : AngularPoint) := chartWave p 0 0
  have hd : ContDiffAt ℝ ω f 0 := (chartT_center.scale.mul ((ha.add hb).add hc)).smooth
  obtain ⟨A⟩ := localization (hd.eventually (by simp))
  refine ⟨f ∘ A.shrink,A.walls (fun _ h => h.of_le le_top) ?_,?_⟩
  · intro p _ h
    unfold f chartWave
    rw [wave_vanish _ h]
    rfl
  · filter_upwards [A.near] with p hp
    rw [Function.comp_apply,hp]
    rfl

theorem h_origin_limit :
    Tendsto (fun x : ℝ => (x^3)⁻¹ • chartWave (0,x,0) 0 0) (𝓝[≠] 0)
      (𝓝 (-Complex.I * cornerOriginH)) := by
  obtain ⟨F,h,hf⟩ := origin_wall_extension
  have ht : Tendsto (fun x : ℝ => ((0,x,0) : AngularPoint)) (𝓝[≠] 0) (𝓝 0) :=
    (show Continuous (fun x : ℝ => ((0,x,0) : AngularPoint)) by fun_prop).continuousAt
      |>.tendsto |>.mono_left nhdsWithin_le_nhds
  rw [← h_origin_jet h hf]
  apply (waveJet_limit h).congr'
  filter_upwards [ht.eventually hf] with x hx
  rw [hx]

end YoungRuns
