import AstraLive.OddUniformDecay

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
open Filter
open scoped Topology ContDiff
noncomputable section

theorem sqrt_smooth {z : ℂ} (h : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ω Complex.sqrt z := by
  have he : Complex.sqrt =ᶠ[𝓝 z] fun w => Complex.exp (Complex.log w * (1/2:ℂ)) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds h] with w hw
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw), one_div]
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact (((Complex.contDiffAt_log h).restrict_scalars ℝ).mul contDiffAt_const).cexp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Center (f : E → ℂ) (a : ℂ) : Prop where
  value : f 0 = a
  smooth : ContDiffAt ℝ ω f 0

namespace Center

variable {f g : E → ℂ} {a b : ℂ}

theorem const (c : ℂ) : Center (fun _ : E => c) c := ⟨rfl,contDiffAt_const⟩

theorem add (hf : Center f a) (hg : Center g b) :
    Center (fun p => f p + g p) (a+b) :=
  ⟨congrArg₂ (· + ·) hf.value hg.value, hf.smooth.add hg.smooth⟩

theorem sub (hf : Center f a) (hg : Center g b) :
    Center (fun p => f p - g p) (a-b) :=
  ⟨congrArg₂ (· - ·) hf.value hg.value, hf.smooth.sub hg.smooth⟩

theorem mul (hf : Center f a) (hg : Center g b) :
    Center (fun p => f p * g p) (a*b) :=
  ⟨congrArg₂ (· * ·) hf.value hg.value, hf.smooth.mul hg.smooth⟩

theorem pow (hf : Center f a) (n : ℕ) :
    Center (fun p => f p ^ n) (a^n) :=
  ⟨congrArg (· ^ n) hf.value, hf.smooth.pow n⟩

theorem inv (hf : Center f a) (ha : a ≠ 0) : Center (fun p => (f p)⁻¹) a⁻¹ :=
  ⟨congrArg (·⁻¹) hf.value, hf.smooth.inv (hf.value ▸ ha)⟩

theorem div (hf : Center f a) (hg : Center g b) (hb : b ≠ 0) :
    Center (fun p => f p / g p) (a/b) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hb)

theorem sqrt (hf : Center f a) (ha : a ∈ Complex.slitPlane) :
    Center (fun p => Complex.sqrt (f p)) (Complex.sqrt a) :=
  ⟨congrArg Complex.sqrt hf.value, (sqrt_smooth (hf.value ▸ ha)).comp 0 hf.smooth⟩

theorem den (hf : Center f a) : Center (fun p => oddRunDen (f p)) (oddRunDen a) :=
  ((const 1).add hf).sub (hf.mul hf)

theorem kernel (hf : Center f a) (ha : oddRunDen a ≠ 0) :
    Center (fun p => oddSymbol (f p)) (oddSymbol a) := by
  exact hf.div hf.den ha

variable {t x y : E → ℂ} (ht : Center t criticalH) (hx : Center x 1) (hy : Center y 1)

include ht hx hy in
theorem pair : Center (fun p => pairEnergy (t p) (x p) (y p)) (pairEnergy criticalH 1 1) :=
  ((ht.mul hx).kernel den_center).add ((ht.mul hy).kernel den_center)

include ht hx hy in
theorem reflected :
    Center (fun p => reflectedSum (t p) (x p) (y p)) (reflectedSum criticalH 1 1) := by
  have he := ht.pair hx hy
  have hg := (const 1).sub he
  exact (((hg.mul (((hx.mul hy).mul (ht.pow 2)).sub (const 1))).div (he.mul ht)
    (mul_ne_zero (by norm_num [pairEnergy_center]) criticalH_ne)).sub hx).sub hy

include ht hx hy in
theorem roots :
    Center (fun p => innerRoot (t p) (x p) (y p)) (innerRoot criticalH 1 1) ∧
    Center (fun p => outerRoot (t p) (x p) (y p)) (outerRoot criticalH 1 1) := by
  have hs := ht.reflected hx hy
  have hd := (hs.pow 2).sub (((const 4).mul hx).mul hy)
  have hp : rootDisc criticalH 1 1 ∈ Complex.slitPlane := by
    rw [rootDisc_center, Complex.mem_slitPlane_iff]
    left
    norm_num [Complex.div_re]
  have hr := hd.sqrt hp
  exact ⟨(hs.add hr).div (const 2) (by norm_num), (hs.sub hr).div (const 2) (by norm_num)⟩

end Center

namespace Center
variable {t x y z : E → ℂ} (ht : Center t criticalH) (hx : Center x 1) (hy : Center y 1)
    (hz : Center z 1)

include ht in
theorem factor {v : E → ℂ} {c : ℂ} (hv : Center v c) (hc : oddRunDen (criticalH*c) ≠ 0) :
    Center (fun p => waveD (t p) (v p)) (waveD criticalH c) :=
  hv.div (ht.mul hv).den hc

include ht hx hy in
theorem first :
    Center (fun p => ampF (t p) (x p) (y p)) (ampF criticalH 1 1) :=
  (ht.factor hx den_center).mul (hx.sub (ht.roots hx hy).2)

include ht hx hy in
theorem crossing :
    Center (fun p => ampC (t p) (x p) (y p)) (ampC criticalH 1 1) :=
  (((ht.factor hx den_center).mul
    (ht.factor hy den_center)).mul (hy.sub hx)).div
    (ht.factor (ht.roots hx hy).2 den_outer_center)
    (div_ne_zero outer_center_ne den_outer_center)

include ht in
theorem scale : Center (fun p => waveScale (t p)) (waveScale criticalH) :=
  ((ht.first (const 1) (const 1)).pow 3).inv (pow_ne_zero _ scale_center)

end Center
end
end YoungRuns
