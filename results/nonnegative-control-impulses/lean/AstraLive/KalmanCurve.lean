import AstraLive.KalmanBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace NonnegativeControl.Kalman

variable {ι : Type}

def traj (e : ι → ℂ) (s : ℝ) : State ι :=
  (Real.exp (-s), fun j => Complex.exp (s * e j))

def velocity (e : ι → ℂ) (n : ℕ) (s : ℝ) : State ι :=
  (Real.exp (-s) * (-1)^n, fun j => Complex.exp (s * e j) * e j ^ n)

lemma analytic [Fintype ι] (e : ι → ℂ) : AnalyticOnNhd ℝ (traj e) Set.univ := by
  intro s _
  have hr : AnalyticAt ℝ (fun s : ℝ => Real.exp (-s)) s := analyticAt_id.neg.rexp
  have hc (j : ι) : AnalyticAt ℝ (fun s : ℝ => Complex.exp (s * e j)) s := by
    have h : AnalyticAt ℝ (fun s : ℝ => (s : ℂ) * e j) s :=
      (Complex.ofRealCLM.analyticAt s).fun_mul analyticAt_const
    exact analyticAt_cexp.restrictScalars.comp h
  exact hr.prod (AnalyticAt.pi hc)

lemma velocity_deriv [Fintype ι] (e : ι → ℂ) (n : ℕ) (s : ℝ) :
    HasDerivAt (velocity e n) (velocity e (n+1) s) s := by
  unfold velocity
  apply HasDerivAt.prodMk
  · simpa only [Pi.neg_apply, id_eq, pow_succ', mul_assoc] using
      ((hasDerivAt_id s).neg.exp.mul_const ((-1 : ℝ)^n))
  · apply hasDerivAt_pi.mpr
    intro j
    simpa only [id_eq, Complex.ofReal_one, one_mul, pow_succ', mul_assoc] using
      (((hasDerivAt_id s).ofReal_comp.mul_const (e j)).cexp.mul_const (e j ^ n))

lemma separate_curve [Fintype ι] {e : ι → ℂ} {N : ℕ} (hc : 1 + 2 * Fintype.card ι = N)
    (hi : LinearIndependent ℝ (fun i : Fin N => moment e i.val))
    (p : State ι →L[ℝ] ℝ) (hp : ∀ s, p (traj e s) = 0) : p = 0 := by
  have hz (n : ℕ) : ∀ s, p (velocity e n s) = 0 := by
    induction n with
    | zero => simpa [velocity, traj] using hp
    | succ n ih =>
      intro s
      have he := p.hasFDerivAt.comp_hasDerivAt s (velocity_deriv e n s)
      have hf : p ∘ velocity e n = fun _ => 0 := funext ih
      rw [hf] at he
      exact he.unique (hasDerivAt_const s 0)
  apply separates hc hi p
  intro n
  simpa [velocity, moment] using hz n 0

lemma period {e : ι → ℂ} {s t c : ℝ} (h : traj e s = c • traj e t) (j : ι) :
    ∃ n : ℤ, (e j).im * (s-t) = n * (2 * Real.pi) := by
  have hc : c = Real.exp (-s - -t) := by
    have hr : Real.exp (-s) = c * Real.exp (-t) := congrArg Prod.fst h
    rw [Real.exp_sub, eq_div_iff (Real.exp_ne_zero _), hr]
  have h₁ : Complex.exp (s * e j) = c • Complex.exp (t * e j) :=
    congrFun (congrArg Prod.snd h) j
  rw [Complex.real_smul, hc, Complex.ofReal_exp, ← Complex.exp_add] at h₁
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h₁
  refine ⟨n, ?_⟩
  have hm := congrArg Complex.im hn
  simp [Complex.mul_im] at hm
  linarith

lemma no_rays {e : ι → ℂ} (i j : ι) (hi : (e i).im = 1) (hj : Irrational (e j).im)
    {s t c : ℝ} (h : traj e s = c • traj e t) : s = t := by
  obtain ⟨n,hn⟩ := period h i
  obtain ⟨m,hm⟩ := period h j
  rw [hi, one_mul] at hn
  rw [hn, ← mul_assoc] at hm
  have he := mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hm
  by_cases h0 : n = 0
  · exact sub_eq_zero.mp (by simpa [h0] using hn)
  · exact ((hj.mul_intCast h0).ne_int m he).elim

end NonnegativeControl.Kalman
