import AstraLive.YoungRuns1a.Profiles

namespace YoungRuns1a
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

theorem den (hf : Center f a) : Center (fun p => runDen (f p)) (runDen a) :=
  ((const 1).sub hf).add (hf.mul hf)

theorem kernel (hf : Center f a) (ha : runDen a ≠ 0) :
    Center (fun p => runKernel (f p)) (runKernel a) := by
  simp only [runKernel, sq]
  exact (hf.mul hf).div hf.den ha

variable {t x y : E → ℂ} (ht : Center t (1/2)) (hx : Center x 1) (hy : Center y 1)

include ht hx hy in
theorem pair : Center (fun p => pairEnergy (t p) (x p) (y p)) (pairEnergy (1/2) 1 1) :=
  ((ht.mul hx).kernel (by norm_num [runDen])).add ((ht.mul hy).kernel (by norm_num [runDen]))

include ht hx hy in
theorem reflected :
    Center (fun p => reflectedSum (t p) (x p) (y p)) (reflectedSum (1/2) 1 1) := by
  have he := ht.pair hx hy
  have hg := he.sub (const 1)
  exact (((he.add (((hx.mul hy).mul (ht.pow 2)).mul hg)).div (ht.mul hg)
    (by norm_num [pairEnergy_center])).sub hx).sub hy

include ht hx hy in
theorem roots :
    Center (fun p => innerRoot (t p) (x p) (y p)) (innerRoot (1/2) 1 1) ∧
    Center (fun p => outerRoot (t p) (x p) (y p)) (outerRoot (1/2) 1 1) := by
  have hs := ht.reflected hx hy
  have hd := (hs.pow 2).sub (((const 4).mul hx).mul hy)
  have hp : rootDisc (1/2) 1 1 ∈ Complex.slitPlane := by
    rw [rootDisc_center, Complex.mem_slitPlane_iff]
    left
    norm_num [Complex.div_re]
  have hr := hd.sqrt hp
  exact ⟨(hs.add hr).div (const 2) (by norm_num), (hs.sub hr).div (const 2) (by norm_num)⟩

end Center
end
end YoungRuns1a
