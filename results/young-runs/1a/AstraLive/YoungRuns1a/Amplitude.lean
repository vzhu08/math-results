import AstraLive.YoungRuns1a.AtCenter

namespace YoungRuns1a
open Filter
open scoped Topology ContDiff
noncomputable section

namespace Center
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {t x y z : E → ℂ} (ht : Center t (1/2)) (hx : Center x 1) (hy : Center y 1)
    (hz : Center z 1)

include ht in
theorem factor {v : E → ℂ} {c : ℂ} (hv : Center v c) (hc : runDen (1/2*c) ≠ 0) :
    Center (fun p => waveD (t p) (v p)) (waveD (1/2) c) :=
  hv.div (ht.mul hv).den hc

include ht hx hy in
theorem first :
    Center (fun p => ampF (t p) (x p) (y p)) (ampF (1/2) 1 1) :=
  (ht.factor hx (by norm_num [runDen])).mul (hx.sub (ht.roots hx hy).2)

include ht hx hy in
theorem crossing :
    Center (fun p => ampC (t p) (x p) (y p)) (ampC (1/2) 1 1) :=
  (((ht.factor hx (by norm_num [runDen])).mul
    (ht.factor hy (by norm_num [runDen]))).mul (hy.sub hx)).div
    (ht.factor (ht.roots hx hy).2 den_outer_center)
    (div_ne_zero outer_center_ne den_outer_center)

include ht in
theorem scale : Center (fun p => waveScale (t p)) (waveScale (1/2)) :=
  ((ht.first (const 1) (const 1)).pow 3).inv (pow_ne_zero _ scale_center)

include ht hx hy hz in
theorem amplitude (r : Order3) (i : Fin 3) :
    Center (fun p => amp r i (t p) (x p) (y p) (z p)) (baseAmp (r,i)) := by
  have ha := ht.scale.mul ((hx.inv one_ne_zero).mul hz)
  have h₁ := ht.first hx hy
  have h₂ := ht.first hx hz
  have h₃ := ht.first hy hz
  by_cases h : i = 0
  · have hh := ha.mul ((const (sign3 r)).mul ((h₁.mul h₂).mul h₃))
    have he : waveScale (1/2) * ((1:ℂ)⁻¹*1) *
        (sign3 r * (ampF (1/2) 1 1 * ampF (1/2) 1 1 * ampF (1/2) 1 1)) = sign3 r := by
      unfold waveScale
      field_simp [scale_center]
      rw [div_eq_iff scale_center, mul_comm]
    simpa only [amp, baseAmp, ordinary, h, ite_true, he] using hh
  have hzero : ampC (1/2) 1 1 = 0 := by simp [ampC, waveC]
  by_cases h' : i = 1
  · have hh := ha.mul ((const (cyclic r)).mul (((ht.crossing hx hy).mul h₂).mul h₃))
    simpa only [amp, baseAmp, amplitudeI, h', one_ne_zero, ite_true, ite_false, hzero, zero_mul,
      mul_zero] using hh
  · have hh := ha.mul ((const (cyclic r)).mul ((h₁.mul h₂).mul (ht.crossing hy hz)))
    simpa only [amp, baseAmp, amplitudeJ, h, h', ite_false, hzero, mul_zero] using hh

include ht hx hy hz in
theorem ratio_smooth (i : Fin 3) :
    Center (fun p => ratio i (t p) (x p) (y p) (z p)) (ratio i (1/2) 1 1 1) := by
  unfold ratio
  split
  · exact const _
  · split
    · exact (ht.roots hx hy).1.mul (hx.inv one_ne_zero)
    · exact ((ht.roots hy hz).2.inv outer_center_ne).mul hz

end Center

theorem ratio_small (i : Fin 3) : ‖ratio i (1/2) 1 1 1‖ < 3/4 := by
  unfold ratio
  split
  · norm_num
  · split
    · simpa using inner_small.trans (by norm_num : (1:ℝ)/4 < 3/4)
    · rw [mul_one, norm_inv, inv_lt_comm₀ (by linarith [outer_large]) (by norm_num)]
      linarith [outer_large]

theorem mode_smooth (p : Point) : ContDiff ℝ ω (mode p) := by
  unfold mode phase
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp.mul
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp

def radialT (s : ℝ) := ((1/2 - s : ℝ) : ℂ)

theorem radial_center : Center (fun q : ℝ × Angle => radialT q.1) (1/2) :=
  ⟨by simp [radialT], (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub contDiff_fst)).contDiffAt⟩

theorem angle_center (r : Order3) (i : Fin 3) :
    Center (fun q : ℝ × Angle => turn r i q.2) 1 :=
  ⟨turn_zero _ _, ((mode_smooth _).comp contDiff_snd).contDiffAt⟩

theorem amp_center (i : Band) :
    Center (fun q : ℝ × Angle => waveAmp (radialT q.1) i q.2) (baseAmp i) :=
  radial_center.amplitude (angle_center _ 0) (angle_center _ 1) (angle_center _ 2) _ _

theorem ratio_center (i : Band) :
    Center (fun q : ℝ × Angle => waveRatio (radialT q.1) i q.2) (ratio i.2 (1/2) 1 1 1) :=
  radial_center.ratio_smooth (angle_center _ 0) (angle_center _ 1) (angle_center _ 2) _

end
end YoungRuns1a
