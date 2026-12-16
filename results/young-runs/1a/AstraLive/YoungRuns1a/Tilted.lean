import AstraLive.YoungRuns1a.SmoothResidual
import AstraLive.YoungRuns1a.Collisions

namespace YoungRuns1a
open Filter
open scoped Topology
noncomputable section

/-- One exponential weight gives a common neighborhood for all moments. -/
def tilt (f : FieldQ) : FieldQ := fun i j => (4/3:ℂ)^(i+j) * f i j

theorem tilt_add (f g : FieldQ) : tilt (f+g) = tilt f + tilt g := by
  funext i j
  exact mul_add _ _ _

theorem tilt_scale (c : ℂ) (f : FieldQ) : tilt (c • f) = c • tilt f := by
  funext i j
  exact mul_left_comm _ _ _

theorem tilt_I (t y z : ℂ) : tilt (defectI t y z) =
    wallBox t (4/3*(t*z⁻¹)) (4/3*z⁻¹) y Prod.fst := by
  funext i j
  simp only [tilt,defectI,wallBox,pow_add,mul_pow]
  ring

theorem tilt_J (t x z : ℂ) : tilt (defectJ t x z) =
    wallBox t (4/3*x) (4/3*t) z Prod.snd := by
  funext i j
  simp only [tilt,defectJ,wallBox,pow_add,mul_pow]
  ring

theorem tilted_remnant {t x y z : Local → ℂ}
    (ht : Center t (1/2)) (hx : Center x 1) (hy : Center y 1) (hz : Center z 1) :
    SmoothQ (fun q => tilt (remnant (t q) (x q) (y q) (z q))) := by
  obtain ⟨hi,ho⟩ := ht.roots hy hz
  have hw := ho.inv outer_center_ne
  have hr : ‖(outerRoot (1/2) 1 1)⁻¹‖ < 1/4 := by
    rw [norm_inv, inv_lt_comm₀ (by linarith [outer_large]) (by norm_num)]
    norm_num
    exact outer_large
  have hd : runDen (1/2*innerRoot (1/2) 1 1) ≠ 0 := by
    rw [inner_center, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    exact den_real_ne _
  have hI := ((ht.crossing hx hy).mul (ht.first hx hz)).mul (ht.first hy hz)
  have hJ := ((ht.first hx hy).mul (ht.first hx hz)).mul (ht.crossing hy hz)
  have h := Center.const (E := Local) (4/3)
  simp only [remnant,tilt_add,tilt_scale,tilt_I,tilt_J]
  apply SmoothQ.add
  · refine SmoothQ.scale hI.near (smooth_wall ht (h.mul (ht.roots hx hy).1)
      (h.mul ht) hz ?_ ?_ (by norm_num [runDen]) _)
    · rw [norm_mul, show ‖(4/3:ℂ)‖ = 4/3 by norm_num]
      linarith [inner_small]
    · norm_num [norm_mul]
  · refine SmoothQ.scale hJ.near (smooth_wall ht (h.mul (ht.mul hw))
      (h.mul hw) hi ?_ ?_ hd _)
    · rw [norm_mul, norm_mul, show ‖(4/3:ℂ)‖ = 4/3 by norm_num,
        show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      linarith
    · rw [norm_mul, show ‖(4/3:ℂ)‖ = 4/3 by norm_num]
      linarith

theorem smooth_tilted : SmoothQ (fun q => tilt (residue q)) := by
  have hX := angle_center .xyz 0
  have hY := angle_center .xyz 1
  have hZ := angle_center .xyz 2
  simp only [residue,residual,tilt_scale,tilt_add]
  exact SmoothQ.scale radial_center.scale.near
    (((tilted_remnant radial_center hX hY hZ).add
      (tilted_remnant radial_center hY hZ hX)).add
      (tilted_remnant radial_center hZ hX hY))

theorem tilted_collision (q : Local) (h : Collision (X q.2) (Y q.2) (Z q.2)) :
    tilt (residue q) = 0 := by
  funext i j
  simp [tilt,residue,residual_collision _ h]

end
end YoungRuns1a
