import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth division along one of two coordinate axes, including the endpoint.
Everything is Banach valued. -/
noncomputable section
namespace YoungRuns

open Set Filter intervalIntegral
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem smooth_integrate_unit {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ → E} (h : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun p => ∫ t in (0 : ℝ)..1, f p t) := by
  simp only [integral_of_le zero_le_one]
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    (measure_Ioc_lt_top.ne) h

def divAxis (f : ℝ × ℝ → E) (p : ℝ × ℝ) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (t * p.1,p.2) (1,0)

variable {f : ℝ × ℝ → E}

omit [CompleteSpace E] in
theorem smooth_divAxis (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (divAxis f) := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2
  unfold divAxis
  apply smooth_integrate_unit
  unfold Function.uncurry
  fun_prop

theorem divAxis_spec (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    f (x,y) = f (0,y) + x • divAxis f (x,y) := by
  have hh := contDiff_infty_iff_fderiv.mp hf
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (u*x,y))
      (x • fderiv ℝ f (t*x,y) (1,0)) t := by
    have h : HasDerivAt (fun u : ℝ => (u*x,y)) (x,0) t := by
      simpa using ((hasDerivAt_id' t).mul_const x).prodMk (hasDerivAt_const t y)
    have he : (x,(0 : ℝ)) = x • ((1 : ℝ),(0 : ℝ)) := by simp
    rw [← map_smul, ← he]
    exact (hh.1 (t*x,y)).hasFDerivAt.comp_hasDerivAt t h
  have hc := hh.2.continuous
  have hcont : Continuous (fun t => x • fderiv ℝ f (t*x,y) (1,0)) := by fun_prop
  unfold divAxis
  rw [← intervalIntegral.integral_smul, integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hcont.intervalIntegrable _ _), one_mul, zero_mul, add_sub_cancel]

def divSecond (f : ℝ × ℝ → E) (p : ℝ × ℝ) := divAxis (f ∘ Prod.swap) p.swap

theorem swap_smooth : ContDiff ℝ ∞ (@Prod.swap ℝ ℝ) :=
  contDiff_snd.prodMk contDiff_fst

omit [CompleteSpace E] in
theorem smooth_divSecond (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (divSecond f) :=
  (smooth_divAxis (hf.comp swap_smooth)).comp
    swap_smooth

theorem divSecond_spec (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    f (x,y) = f (x,0) + y • divSecond f (x,y) :=
  divAxis_spec (hf.comp swap_smooth) y x

theorem mixed_spec (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    f (x,y) = f (0,0) + x • divAxis f (x,0) + y • divSecond f (0,y) +
      (x*y) • divSecond (divAxis f) (x,y) := by
  rw [divAxis_spec hf x y, divSecond_spec hf 0 y,
    divSecond_spec (smooth_divAxis hf) x y, smul_add, mul_smul]
  abel


def smoothQuot (g : ℝ → E) (s : ℝ) := divAxis (fun p => g p.1) (s,0)

theorem smoothQuot_spec {g : ℝ → E} (h : ContDiff ℝ ∞ g) (s : ℝ) :
    g s = g 0 + s • smoothQuot g s :=
  divAxis_spec (h.comp contDiff_fst) s 0

omit [CompleteSpace E] in
theorem smooth_smoothQuot {g : ℝ → E} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (smoothQuot g) :=
  (smooth_divAxis (h.comp contDiff_fst)).comp (contDiff_id.prodMk contDiff_const)

def fromParam (g : ℝ → E) (s : ℝ) := ∫ x in s..1, g x

theorem smooth_fromParam {g : ℝ → E} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fromParam g) := by
  have hd (s : ℝ) : HasDerivAt (fromParam g) (-g s) s :=
    integral_hasDerivAt_left (h.continuous.intervalIntegrable s 1)
      (h.continuous.stronglyMeasurableAtFilter _ _) h.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hd s).differentiableAt, ?_⟩
  rw [show deriv (fromParam g) = -g from funext fun s => (hd s).deriv]
  exact h.neg

end YoungRuns
