import AstraLive.OddLiftedError

/-! The residual is analytic into ℓ² even after exponential weighting. -/
noncomputable section
namespace YoungRuns
open scoped ContDiff
open Filter Topology

theorem outer_inverse_half : ‖(outerRoot criticalH 1 1)⁻¹‖ ≤ 1/2 := by
  rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith [outer_large])]
  linarith [outer_large]

theorem outer_inverse_small : ‖(outerRoot criticalH 1 1)⁻¹‖ ≤ 3/4 :=
  outer_inverse_half.trans (by norm_num)

theorem inner_den : oddRunDen (criticalH * innerRoot criticalH 1 1) ≠ 0 := by
  refine (den_unit_closed ?_).ne_zero
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (criticalH_norm.le.trans
    (by norm_num))).trans inner_small.le

namespace Center
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t x y z : E → ℂ} {d a b : ℂ}

theorem geometric (hx : Center x a) (hy : Center y b) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ContDiffAt ℝ ω (fun p => geometricQ (x p) (y p)) 0 := by
  have h : ContDiffAt ℝ ω (fun q : ℂ × ℂ => geometricQ q.1 q.2) (x 0,y 0) := by
    rw [hx.value, hy.value]
    exact geometricQ_smooth ha hb
  exact h.comp 0 (hx.smooth.prodMk hy.smooth)

theorem smooth_add {f g : E → Lattice} (hf : ContDiffAt ℝ ω f 0) (hg : ContDiffAt ℝ ω g 0) :
    ContDiffAt ℝ ω (fun p => f p + g p) 0 := hf.add hg

theorem smooth_scale {f : E → ℂ} {g : E → Lattice} (hf : Center f a)
    (hg : ContDiffAt ℝ ω g 0) : ContDiffAt ℝ ω (fun p => f p • g p) 0 :=
  hf.smooth.smul hg

variable (ht : Center t criticalH) (hx : Center x 1) (hy : Center y 1) (hz : Center z 1)

include ht in
theorem pole {v : E → ℂ} (hv : Center v a) (h : oddRunDen (criticalH*a) ≠ 0) (r : ℂ) :
    Center (fun p => polePart (t p) (v p) r) (polePart criticalH a r) :=
  ((ht.mul (ht.factor hv h)).mul ((const r).add (ht.mul hv))).div (const _) rates_ne

include ht hx hy hz in
theorem upJ (hd : ‖d‖ ≤ 4/3) :
    ContDiffAt ℝ ω (fun p => liftJ d (t p) (innerRoot (t p) (x p) (y p)) (z p)) 0 := by
  have h (r : ℂ) (hr : ‖r‖ < 5/3) := (ht.pole hz den_center r).smooth.smul
    (((const d).mul (ht.roots hx hy).1).geometric ((const d).mul (ht.mul (const r)))
      (scaled_small hd (inner_small.le.trans (by norm_num))) (pole_small hd criticalH_norm.le hr))
  exact (h _ rates_small.1).sub (h _ rates_small.2)

include ht hx hy in
theorem upI (hd : ‖d‖ ≤ 4/3) :
    ContDiffAt ℝ ω (fun p => liftI d (t p) (innerRoot (t p) (x p) (y p))
      (outerRoot (t p) (x p) (y p))) 0 := by
  have hi := (ht.roots hx hy).1
  have ho := (ht.roots hx hy).2.inv outer_center_ne
  have hb : ‖(criticalH : ℂ) * (outerRoot criticalH 1 1)⁻¹‖ ≤ 9/20 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (outer_inverse_small.trans
      (by norm_num))).trans criticalH_norm.le
  have h (r : ℂ) (hr : ‖r‖ < 5/3) := (ht.pole hi inner_den r).smooth.smul
    (((const d).mul ((ht.mul ho).mul (const r))).geometric ((const d).mul ho)
      (pole_small hd hb hr) (scaled_small hd outer_inverse_half))
  exact (h _ rates_small.1).sub (h _ rates_small.2)

include ht hx hy hz in
theorem upRemnant (hd : ‖d‖ ≤ 4/3) :
    ContDiffAt ℝ ω (fun p => liftRemnant d (t p) (x p) (y p) (z p)) 0 := by
  have hf := ht.first hx hz
  have hi := ((ht.crossing hx hy).mul hf).mul (ht.first hy hz)
  have hj := ((ht.first hx hy).mul hf).mul (ht.crossing hy hz)
  exact smooth_add (hi.smooth_scale (ht.upJ hx hy hz hd)) (hj.smooth_scale (ht.upI hy hz hd))

include ht hx hy hz in
theorem upResidual (hd : ‖d‖ ≤ 4/3) :
    ContDiffAt ℝ ω (fun p => liftResidual d (t p) (x p) (y p) (z p)) 0 :=
  ht.scale.smooth_scale (smooth_add (smooth_add (ht.upRemnant hx hy hz hd) (ht.upRemnant hy hz hx hd))
    (ht.upRemnant hz hx hy hd))

theorem tendsto {f : E → ℂ} (h : Center f a) : Tendsto f (𝓝 0) (𝓝 a) :=
  h.value ▸ h.smooth.continuousAt.tendsto

include ht hx hy hz in
theorem upRepresents (hd : ‖d‖ ≤ 4/3) :
    ∀ᶠ p in 𝓝 (0 : E), LiftQ d (liftResidual d (t p) (x p) (y p) (z p))
      (residual (t p) (x p) (y p) (z p)) := by
  filter_upwards [ht.tendsto.norm.eventually (gt_mem_nhds criticalH_norm),
    eventually_decay ht.tendsto hx.tendsto hy.tendsto,
    eventually_decay ht.tendsto hy.tendsto hz.tendsto,
    eventually_decay ht.tendsto hz.tendsto hx.tendsto] with p a b c e
  exact lifted_residual hd a.le b c e

end Center
end YoungRuns
