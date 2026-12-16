import AstraLive.HProfiles
import AstraLive.PeerCutoff

/- H specialization of Amplitude. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {t x y z : E → ℂ} (ht : Center t criticalH) (hx : Center x 1) (hy : Center y 1)
    (hz : Center z 1)

include ht hx hy hz in
theorem amplitude (r : Order3) (i : Fin 3) :
    Center (fun p => amp r i (t p) (x p) (y p) (z p)) (baseAmp (r,i)) := by
  have ha := ht.scale.mul ((hx.inv one_ne_zero).mul hz)
  have h₁ := ht.first hx hy
  have h₂ := ht.first hx hz
  have h₃ := ht.first hy hz
  by_cases h : i = 0
  · have hh := ha.mul ((YoungRuns.Center.const (sign3 r)).mul ((h₁.mul h₂).mul h₃))
    have he : waveScale criticalH * ((1:ℂ)⁻¹*1) *
        (sign3 r * (ampF criticalH 1 1 * ampF criticalH 1 1 * ampF criticalH 1 1)) = sign3 r := by
      unfold waveScale
      field_simp [scale_center]
    simpa only [amp, baseAmp, ordinary, h, ite_true, he] using hh
  have hzero : ampC criticalH 1 1 = 0 := by simp [ampC, waveC]
  by_cases h' : i = 1
  · have hh := ha.mul ((YoungRuns.Center.const (cyclic r)).mul (((ht.crossing hx hy).mul h₂).mul h₃))
    simpa only [amp, baseAmp, amplitudeI, h', one_ne_zero, ite_true, ite_false, hzero, zero_mul,
      mul_zero] using hh
  · have hh := ha.mul ((YoungRuns.Center.const (cyclic r)).mul ((h₁.mul h₂).mul (ht.crossing hy hz)))
    simpa only [amp, baseAmp, amplitudeJ, h, h', ite_false, hzero, mul_zero] using hh

include ht hx hy hz in
theorem ratio_smooth (i : Fin 3) :
    Center (fun p => ratio i (t p) (x p) (y p) (z p)) (ratio i criticalH 1 1 1) := by
  unfold ratio
  split
  · exact YoungRuns.Center.const _
  · split
    · exact (ht.roots hx hy).1.mul (hx.inv one_ne_zero)
    · exact ((ht.roots hy hz).2.inv outer_center_ne).mul hz

theorem ratio_small (i : Fin 3) : ‖ratio i criticalH 1 1 1‖ < 3/4 := by
  unfold ratio
  split
  · norm_num
  · split
    · simpa using inner_small.trans (by norm_num : (1:ℝ)/2 < 3/4)
    · rw [mul_one, norm_inv, inv_lt_comm₀ (by linarith [YoungRuns.outer_large]) (by norm_num)]
      linarith [YoungRuns.outer_large]

theorem radial_center : Center (fun q : ℝ × Angle => radialT q.1) criticalH :=
  ⟨by simp [radialT], (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub contDiff_fst)).contDiffAt⟩

theorem angle_center (r : Order3) (i : Fin 3) :
    Center (fun q : ℝ × Angle => turn r i q.2) 1 :=
  ⟨turn_zero _ _, ((mode_smooth _).comp contDiff_snd).contDiffAt⟩

theorem amp_center (i : Band) :
    Center (fun q : ℝ × Angle => waveAmp (radialT q.1) i q.2) (baseAmp i) :=
  amplitude radial_center (angle_center _ 0) (angle_center _ 1) (angle_center _ 2) _ _

theorem ratio_center (i : Band) :
    Center (fun q : ℝ × Angle => waveRatio (radialT q.1) i q.2) (ratio i.2 criticalH 1 1 1) :=
  ratio_smooth radial_center (angle_center _ 0) (angle_center _ 1) (angle_center _ 2) _

end
end YoungRuns1b
