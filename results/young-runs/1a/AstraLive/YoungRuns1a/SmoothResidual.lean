import AstraLive.YoungRuns1a.GeometricQ

namespace YoungRuns1a
open Filter
open scoped Topology
noncomputable section

def wallBox (t x y v : ℂ) (d : Cell → ℕ) : FieldQ :=
  fun i j => x^i * y^j * wallFactor t (d (i,j)) v

theorem wall_box_parts (t x y v : ℂ) (d : Cell → ℕ) :
    wallBox t x y v d =
      (t * waveD t v) • boxField x y (fun p => (cycleCoeff (d p + 1) : ℂ)) +
      (t * waveD t v * (-(t*v))) • boxField x y (fun p => (cycleCoeff (d p) : ℂ)) := by
  funext i j
  simp only [wallBox,wallFactor,boxField,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem smooth_wall {t x y v : Local → ℂ} {a b c : ℂ}
    (ht : Center t (1/2)) (hx : Center x a) (hy : Center y b) (hv : Center v c)
    (ha : ‖a‖ < 3/4) (hb : ‖b‖ < 3/4) (hd : runDen (1/2*c) ≠ 0) (d : Cell → ℕ) :
    SmoothQ (fun q => wallBox (t q) (x q) (y q) (v q) d) := by
  have hh := ht.mul (ht.factor hv hd)
  simp only [wall_box_parts]
  apply SmoothQ.add
  · exact SmoothQ.scale hh.near (smooth_box hx hy ha hb (fun _ => norm_cycle _))
  · have hn : SmoothNear (fun q => t q * waveD (t q) (v q) * (-(t q * v q))) :=
      (hh.near.and (ht.mul hv).near).mono fun _ h => h.1.mul h.2.neg
    exact SmoothQ.scale hn (smooth_box hx hy ha hb (fun _ => norm_cycle _))

variable {t x y z : Local → ℂ} (ht : Center t (1/2)) (hx : Center x 1) (hy : Center y 1)
    (hz : Center z 1)

include ht hx hy hz in
theorem smooth_remnant :
    SmoothQ (fun q => remnant (t q) (x q) (y q) (z q)) := by
  obtain ⟨hi,ho⟩ := ht.roots hy hz
  have hw := ho.inv outer_center_ne
  have hr : ‖(outerRoot (1/2) 1 1)⁻¹‖ < 3/4 := by
    rw [norm_inv, inv_lt_comm₀ (by linarith [outer_large]) (by norm_num)]
    linarith [outer_large]
  have hp : ‖(1/2:ℂ)*(outerRoot (1/2) 1 1)⁻¹‖ < 3/4 := by
    rw [norm_mul]
    rw [norm_inv] at hr
    norm_num
    linarith
  have hd : runDen (1/2*innerRoot (1/2) 1 1) ≠ 0 := by
    rw [inner_center, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    exact den_real_ne _
  have hI := ((ht.crossing hx hy).mul (ht.first hx hz)).mul (ht.first hy hz)
  have hJ := ((ht.first hx hy).mul (ht.first hx hz)).mul (ht.crossing hy hz)
  apply SmoothQ.add
  · exact SmoothQ.scale hI.near (smooth_wall ht (ht.roots hx hy).1 ht hz
      (inner_small.trans (by norm_num)) (by norm_num) (by norm_num [runDen]) Prod.snd)
  · have he (q : Local) : defectI (t q) (innerRoot (t q) (y q) (z q))
        (outerRoot (t q) (y q) (z q)) =
      wallBox (t q) (t q*(outerRoot (t q) (y q) (z q))⁻¹)
        (outerRoot (t q) (y q) (z q))⁻¹ (innerRoot (t q) (y q) (z q)) Prod.fst := by
      funext i j
      unfold defectI wallBox
      rw [mul_comm _ ((t q * _) ^ i)]
    apply SmoothQ.scale hJ.near
    simp only [he]
    exact smooth_wall ht (ht.mul hw) hw hi hp hr hd _

def residue (q : Local) :=
  residual (radialT q.1) (X q.2) (Y q.2) (Z q.2)

theorem smooth_residue : SmoothQ residue := by
  have hX := angle_center .xyz 0
  have hY := angle_center .xyz 1
  have hZ := angle_center .xyz 2
  exact SmoothQ.scale radial_center.scale.near
    (((smooth_remnant radial_center hX hY hZ).add
      (smooth_remnant radial_center hY hZ hX)).add
      (smooth_remnant radial_center hZ hX hY))

end
end YoungRuns1a
