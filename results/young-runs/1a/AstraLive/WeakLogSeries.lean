import AstraLive.WeakEuler
import AstraLive.LogExpansionUniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace YoungRuns

open Filter Set Polynomial
open scoped Topology ContDiff

def logTerm (n : ℕ) (p : Polynomial ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ n * p.eval (Real.log x : ℂ)

def logTrunc (P : ℕ → Polynomial ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (N+1), logTerm i (P i) x

def thetaPoly (P : ℕ → Polynomial ℂ) (n : ℕ) :=
  C (n : ℂ) * P n + derivative (P n)

structure WeakLogExpansion (f : ℝ → ℂ) (P : ℕ → Polynomial ℂ) : Prop where
  smooth : SmoothRight f
  error : ∀ N, WeakSmall N (fun x => f x - logTrunc P N x)

variable {f g : ℝ → ℂ} {P Q : ℕ → Polynomial ℂ} {n : ℕ} {x : ℝ}

theorem smooth_logTerm (hx : 0 < x) (i : ℕ) (p : Polynomial ℂ) :
    ContDiffAt ℝ ∞ (logTerm i p) x := by
  have hl : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.log t : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')
  apply (Complex.ofRealCLM.contDiff.contDiffAt.pow i).mul
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact contDiffAt_const.mul (hl.pow n)

theorem euler_logTerm (hx : 0 < x) (i : ℕ) (p : Polynomial ℂ) :
    realEuler (logTerm i p) x =
      logTerm i (C (i : ℂ) * p + derivative p) x := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hlog := (p.hasDerivAt (Real.log x : ℂ)).comp x
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have h := (hd.fun_pow i).fun_mul hlog
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  unfold realEuler logTerm
  simp only [Function.comp_def] at h
  rw [h.deriv, eval_add, eval_mul, eval_C, Complex.ofReal_inv]
  cases i with
  | zero => simp; field_simp
  | succ i =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem smooth_logTrunc (hx : 0 < x) (P : ℕ → Polynomial ℂ) (N : ℕ) :
    ContDiffAt ℝ ∞ (logTrunc P N) x :=
  ContDiffAt.sum fun i _ => smooth_logTerm hx i (P i)

theorem HasLogExpansion.weak (h : HasLogExpansion f P) (hs : SmoothRight f) :
    WeakLogExpansion f P := by
  refine ⟨hs, fun N => WeakSmall.of_strong ?_ (h N)⟩
  filter_upwards [hs, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hf hx
  exact hf.sub (smooth_logTrunc hx P N)

theorem WeakLogExpansion.euler (h : WeakLogExpansion f P) :
    WeakLogExpansion (realEuler f) (thetaPoly P) := by
  refine ⟨h.smooth.euler, fun N => (h.error N).euler.congr ?_⟩
  filter_upwards [h.smooth, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hf hx
  have ht := (smooth_logTrunc hx P N).differentiableAt (by simp)
  unfold realEuler
  rw [deriv_fun_sub (hf.differentiableAt (by simp)) ht, mul_sub]
  congr 1
  unfold logTrunc
  rw [deriv_fun_sum (fun i _ => (smooth_logTerm hx i (P i)).differentiableAt (by simp)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => euler_logTerm hx i (P i)

theorem WeakLogExpansion.iterate (h : WeakLogExpansion f P) (k : ℕ) :
    WeakLogExpansion (realEuler^[k] f) (thetaPoly^[k] P) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.euler

private theorem detecting_test (n : ℕ) :
    ∃ w : ℝ → ℂ, EulerTest w ∧ (∫ x in (1 : ℝ)..2, (x : ℂ) ^ n * w x) ≠ 0 := by
  let b : ContDiffBump (3/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have hz {y : ℝ} (hy : b.rOut < dist y (3/2)) :
      (fun x => (b x : ℂ)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isOpen_lt (continuous_const (y := b.rOut)) (continuous_id.dist (continuous_const (y := (3/2 : ℝ))))
      |>.mem_nhds hy] with x hx
    rw [b.zero_of_le_dist (x := x) (le_of_lt hx), Complex.ofReal_zero]
  refine ⟨fun x => (b x : ℂ), ⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
    hz (by norm_num [b, Real.dist_eq]), hz (by norm_num [b, Real.dist_eq])⟩, ?_⟩
  have hc : Continuous (fun x : ℝ => x ^ n * b x) :=
    (continuous_id.pow n).mul b.continuous
  have hp : 0 < ∫ x in (1 : ℝ)..2, x ^ n * b x := by
    refine intervalIntegral.integral_pos (by norm_num) hc.continuousOn ?_
      ⟨3/2, by norm_num, ?_⟩
    · exact fun x hx => mul_nonneg (pow_nonneg (zero_lt_one.trans hx.1).le _) b.nonneg
    · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      positivity
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

private theorem const_logTerm_zero {c : ℂ} (h : WeakSmall n (logTerm n (C c))) : c = 0 := by
  obtain ⟨w, hw, hn⟩ := detecting_test n
  have hl : Tendsto (fun _ : ℝ => c * (∫ x in (1 : ℝ)..2, (x : ℂ)^n * w x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply (h.limit w hw).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
    have hη' := Complex.ofReal_ne_zero.mpr (ne_of_gt hη)
    rw [div_eq_iff (pow_ne_zero _ hη'), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [logTerm, eval_C, Complex.ofReal_mul, mul_pow]
    ring
  exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl)).resolve_right hn

/-- The operator `θ - n` lowers a log polynomial to its derivative.
Once the polynomial is constant, a single positive bump detects it. -/
theorem weak_logTerm_zero (n : ℕ) (p : Polynomial ℂ) (h : WeakSmall n (logTerm n p)) :
    p = 0 := by
  induction p using WellFounded.induction (measure (fun p : Polynomial ℂ => p.natDegree)).wf with
  | h p ih =>
    by_cases hp : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hp] at h ⊢
      rw [const_logTerm_zero h, map_zero]
    exfalso
    apply hp
    apply derivative_eq_zero.mp
    apply ih _ (natDegree_derivative_lt hp)
    apply (h.euler.sub (h.scale n)).congr
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    rw [euler_logTerm hx]
    simp only [logTerm, eval_add, eval_mul, eval_C]
    ring

theorem WeakLogExpansion.unique (h : WeakLogExpansion f P) (k : WeakLogExpansion g Q)
    (he : f =ᶠ[𝓝[>] (0 : ℝ)] g) : P = Q := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply sub_eq_zero.mp
    apply weak_logTerm_zero n
    apply ((k.error n).sub (h.error n)).congr
    filter_upwards [he] with x hx
    have hprev : (∑ i ∈ Finset.range n, logTerm i (P i) x) =
        ∑ i ∈ Finset.range n, logTerm i (Q i) x :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    simp only [logTrunc, Finset.sum_range_succ, hprev, hx]
    simp only [logTerm, eval_sub]
    ring

end YoungRuns
