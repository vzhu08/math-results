import AstraLive.ScaledLogRemainder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Weak estimates on the positive germ. The derivative of a small error need
not be pointwise small. After testing at a fixed relative scale, the Euler
operator preserves the same order of smallness.
-/

noncomputable section
namespace YoungRuns

open Filter Set
open scoped Topology ContDiff

def realEuler (f : ℝ → ℂ) (x : ℝ) := (x : ℂ) * deriv f x

def SmoothRight (f : ℝ → ℂ) : Prop :=
  ∀ᶠ x in 𝓝[>] (0 : ℝ), ContDiffAt ℝ ∞ f x

structure EulerTest (w : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  left : w =ᶠ[𝓝 (1 : ℝ)] fun _ => 0
  right : w =ᶠ[𝓝 (2 : ℝ)] fun _ => 0

structure WeakSmall (n : ℕ) (f : ℝ → ℂ) : Prop where
  smooth : SmoothRight f
  limit : ∀ w : ℝ → ℂ, EulerTest w →
    Tendsto (fun η : ℝ => (∫ x in (1 : ℝ)..2, f (η * x) * w x) / (η : ℂ) ^ n)
      (𝓝[>] (0 : ℝ)) (𝓝 0)

theorem on_rescaled_interval {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), p x) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ uIcc (1 : ℝ) 2, p (η * x) := by
  obtain ⟨b, hb, hclose⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < b / 2 by positivity)] with η hη
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  exact hclose ⟨mul_pos hη.1 (zero_lt_one.trans_le hx.1),
    (mul_le_mul_of_nonneg_left hx.2 hη.1.le).trans_lt (by linarith [hη.2])⟩

variable {n : ℕ} {f g w : ℝ → ℂ}

theorem right_locally {α : Type*} {a b : ℝ → α}
    (h : a =ᶠ[𝓝[>] (0 : ℝ)] b) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), a =ᶠ[𝓝 x] b := by
  obtain ⟨r, hr, he⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact he hy

theorem SmoothRight.congr (h : SmoothRight f) (e : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    SmoothRight g := by
  filter_upwards [h, right_locally e] with x hx he
  exact hx.congr_of_eventuallyEq he.symm

theorem SmoothRight.euler (h : SmoothRight f) : SmoothRight (realEuler f) := by
  filter_upwards [h] with x hx
  exact Complex.ofRealCLM.contDiff.contDiffAt.mul (hx.derivWithin (by simp))

theorem WeakSmall.congr (h : WeakSmall n f) (e : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    WeakSmall n g := by
  refine ⟨h.smooth.congr e, fun w hw => (h.limit w hw).congr' ?_⟩
  filter_upwards [on_rescaled_interval e] with η he
  exact congrArg (· / (η : ℂ) ^ n) (intervalIntegral.integral_congr fun x hx => by rw [he x hx])

theorem WeakSmall.of_strong (hs : SmoothRight f)
    (h : Tendsto (fun x : ℝ => f x / (x : ℂ) ^ n) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    WeakSmall n f := by
  refine ⟨hs, fun w hw => ?_⟩
  let v := fun x : ℝ => (x : ℂ) ^ n * w x
  have hv : Continuous v := (Complex.continuous_ofReal.pow n).mul hw.smooth.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hv.continuousOn
  refine (scaled_log_remainder_pairing (fun _ => v) ((norm_nonneg _).trans
    (hC 1 (by norm_num))) h (Eventually.of_forall fun _ => hC)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hx.1).ne'
  simp only [v, Complex.ofReal_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem WeakSmall.add (h : WeakSmall n f) (k : WeakSmall n g) :
    WeakSmall n (fun x => f x + g x) := by
  refine ⟨?_, fun w hw => ?_⟩
  · filter_upwards [h.smooth, k.smooth] with x hf hg
    exact hf.add hg
  have hl := (h.limit w hw).add (k.limit w hw)
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [on_rescaled_interval h.smooth, on_rescaled_interval k.smooth] with η hf hg
  have hc {u : ℝ → ℂ} (hu : ∀ x ∈ uIcc (1 : ℝ) 2, ContDiffAt ℝ ∞ u (η * x)) :
      ContinuousOn (fun x => u (η * x) * w x) (uIcc 1 2) :=
    fun x hx => (((hu x hx).continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
      hw.smooth.continuous.continuousAt).continuousWithinAt
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (hc hf).intervalIntegrable (hc hg).intervalIntegrable,
    add_div]

theorem WeakSmall.scale (h : WeakSmall n f) (c : ℂ) :
    WeakSmall n (fun x => c * f x) := by
  refine ⟨?_, fun w hw => ?_⟩
  · filter_upwards [h.smooth] with x hf
    exact contDiffAt_const.mul hf
  have hl := (tendsto_const_nhds (x := c)).mul (h.limit w hw)
  rw [mul_zero] at hl
  apply hl.congr
  intro η
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem WeakSmall.sub (h : WeakSmall n f) (k : WeakSmall n g) :
    WeakSmall n (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.scale (-1))

theorem EulerTest.times (hw : EulerTest w) {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) :
    EulerTest (fun x => v x * w x) := by
  refine ⟨hv.mul hw.smooth, ?_, ?_⟩
  · filter_upwards [hw.left] with x hx
    rw [hx, mul_zero]
  · filter_upwards [hw.right] with x hx
    rw [hx, mul_zero]

theorem EulerTest.differentiate (hw : EulerTest w) : EulerTest (deriv w) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hw.smooth).2, ?_, ?_⟩
  · simpa using hw.left.deriv
  · simpa using hw.right.deriv

theorem WeakSmall.shift (h : WeakSmall n f) (i : ℕ) :
    WeakSmall (i + n) (fun x : ℝ => (x : ℂ) ^ i * f x) := by
  refine ⟨?_, fun w hw => ?_⟩
  · filter_upwards [h.smooth] with x hx
    exact (Complex.ofRealCLM.contDiff.contDiffAt.pow i).mul hx
  apply (h.limit _ (hw.times (Complex.ofRealCLM.contDiff.pow i))).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
  have hη' := Complex.ofReal_ne_zero.mpr (ne_of_gt hη)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, mul_pow, mul_assoc,
    intervalIntegral.integral_const_mul, pow_add]
  field_simp
  apply intervalIntegral.integral_congr
  intro x _
  ring

/-- Integration by parts at fixed scale gives the transpose `w ↦ -(x w)'`.
No bound on any derivative of the original error enters the estimate. -/
theorem WeakSmall.euler (h : WeakSmall n f) : WeakSmall n (realEuler f) := by
  refine ⟨h.smooth.euler, fun w hw => ?_⟩
  let u := fun x : ℝ => (x : ℂ) * w x
  have hu : EulerTest u := hw.times Complex.ofRealCLM.contDiff
  have hl := (h.limit _ hu.differentiate).neg
  rw [neg_zero] at hl
  apply hl.congr'
  filter_upwards [on_rescaled_interval h.smooth] with η hf
  let v := fun x => f (η * x)
  let v' := fun x => (η : ℂ) * deriv f (η * x)
  have dv (x : ℝ) (hx : x ∈ uIcc (1 : ℝ) 2) : HasDerivAt v (v' x) x := by
    have dh : HasDerivAt (fun y => η * y) η x := by
      simpa using (hasDerivAt_id x).const_mul η
    simpa only [v, v', Function.comp_def, Complex.real_smul] using
      ((hf x hx).differentiableAt (by simp)).hasDerivAt.scomp x dh
  have du (x : ℝ) (_ : x ∈ uIcc (1 : ℝ) 2) : HasDerivAt u (deriv u x) x :=
    (hu.smooth.differentiable (by simp) x).hasDerivAt
  have cv : ContinuousOn v' (uIcc 1 2) := fun x hx =>
    (continuousAt_const.mul (((hf x hx).derivWithin (m := ∞) (by simp)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul du dv
    (hu.differentiate.smooth.continuous.intervalIntegrable _ _) cv.intervalIntegrable
  rw [hu.left.eq_of_nhds, hu.right.eq_of_nhds, zero_mul, zero_mul, sub_zero, zero_sub] at eq
  rw [← neg_div]
  congr 1
  calc
    _ = -(∫ x in (1 : ℝ)..2, deriv u x * v x) := by
      congr 1
      exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
    _ = _ := by
      rw [← eq]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [u, v', realEuler, Complex.ofReal_mul]
      ring

end YoungRuns
