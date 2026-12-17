import AstraLive.Tube
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Finset Real
namespace PortTube

theorem inverse_moments (p : ℂ[X]) (d K : ℕ) (r : Fin d → ℂ)
    (hf : p = C p.leadingCoeff * ∏ i, (X-C (r i))) (hc : p.coeff 0 ≠ 0)
    (hz : ∀ k : ℕ, 0 < k → k ≤ K → p.coeff k = 0) :
    ∀ k : ℕ, 0 < k → k ≤ K → ∑ i, ((0:ℂ) - r i)⁻¹ ^ k = 0 := by
  let f := fun i => (X-C (r i))
  let q := fun i => C p.leadingCoeff * ∏ j ∈ univ.erase i, f j
  have fact (i) : (X-C (r i)) * q i = p := by
    unfold q
    change f i * _ = _
    rw [mul_left_comm,show f i * ∏ j ∈ univ.erase i, f j = ∏ j, f j from
      mul_prod_erase _ f (mem_univ _)]
    exact hf.symm
  have deriv : derivative p = ∑ i, q i := by
    have h := congrArg derivative hf
    rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_prod_finset,mul_sum] at h
    simpa only [derivative_X_sub_C,mul_one] using h
  have init (i) : (0-r i)*(q i).coeff 0 = p.coeff 0 := by
    simpa [sub_mul] using congrArg (fun a : ℂ[X] => a.coeff 0) (fact i)
  have nz (i) : 0-r i ≠ 0 := left_ne_zero_of_mul (by rw [init]; exact hc)
  have step (i j) (hj : j < K) :
      (q i).coeff j = p.coeff 0 * (-1)^j * (0-r i)⁻¹ ^ (j+1) := by
    induction j with
    | zero =>
      rw [pow_zero,mul_one,zero_add,pow_one,← div_eq_mul_inv,eq_div_iff (nz i),mul_comm]
      exact init i
    | succ j ih =>
      have eq := congrArg (fun a : ℂ[X] => a.coeff (j+1)) (fact i)

      rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul (a:=r i),hz _ (by omega) hj.le] at eq
      rw [pow_succ _ (j+1),← mul_assoc (p.coeff 0 * (-1)^(j+1)),
        ← div_eq_mul_inv,eq_div_iff (nz i),pow_succ (-1) j]
      rw [ih (by omega)] at eq
      linear_combination eq
  rintro (_|j) hj hk
  · omega
  have hu := congrArg (fun a : ℂ[X] => a.coeff j) deriv

  rw [coeff_derivative,hz _ (by omega) hk,zero_mul,finsetSum_coeff] at hu
  simp_rw [fun i => step i j (by omega)] at hu
  rw [← mul_sum] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_left (mul_ne_zero hc (by simp))

theorem factors (p : ℂ[X]) (h : p.Splits) :
    ∃ (d : ℕ) (r : Fin d → ℂ), d = p.natDegree ∧
    p = C p.leadingCoeff * ∏ i, (X-C (r i)) := by
  let l := p.roots.toList
  refine ⟨l.length,l.get,by simp [l,h.natDegree_eq_card_roots],h.eq_prod_roots.trans ?_⟩
  have e : p.roots = (l : Multiset ℂ) := by simp [l]
  rw [e,Multiset.map_coe,Multiset.prod_coe]
  have el : l.map (fun x => X-C x) = List.ofFn (fun i => X-C (l.get i)) := by
    change _ = List.ofFn ((fun x : ℂ => X-C x) ∘ l.get)
    rw [← List.map_ofFn,List.ofFn_get]
  rw [el,List.prod_ofFn]

private theorem log_one (z : ℂ) (s : ℝ) (h : (s:ℂ) - z ≠ 0) :
    HasDerivAt (fun t : ℝ => log ‖(t:ℂ)-z‖) (((s:ℂ)-z)⁻¹).re s := by
  have hlog : (fun t : ℝ => log ‖(t:ℂ) - z‖) =
      (fun t : ℝ => log (Complex.normSq ((t:ℂ) - z)) / 2) := by
    funext t
    rw [← Complex.sq_norm, Real.log_pow, Nat.cast_ofNat]
    ring
  have hn : Complex.normSq ((s:ℂ) - z) ≠ 0 := by
    rw [← Complex.sq_norm]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  have hd : HasDerivAt (fun t : ℝ => t - z.re) 1 s :=
    (hasDerivAt_id s).sub_const z.re
  have hsq : HasDerivAt (fun t : ℝ => Complex.normSq ((t:ℂ) - z))
      (2 * ((s:ℂ) - z).re) s := by
    simpa only [Pi.mul_apply, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, pow_two, two_mul, one_mul, mul_one]
      using (hd.mul hd).add_const ((0 - z.im) * (0 - z.im))
  have heq : (((s:ℂ) - z)⁻¹).re =
      (2 * ((s:ℂ) - z).re / Complex.normSq ((s:ℂ) - z)) / 2 := by
    rw [Complex.inv_re]
    ring
  rw [hlog, heq]
  exact (hsq.log hn).div_const 2

theorem growth (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ p : ℂ[X], p.Splits →
      (∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 → ∀ z : ℂ, ‖(s:ℂ)-z‖ < δ → p.eval z ≠ 0) →
      (∀ k : ℕ, 0 < k → k ≤ K → p.coeff k = 0) →
      ‖p.eval 1‖ ≤ ‖p.eval 0‖ * exp (ε*p.natDegree) := by
  obtain ⟨K,hK⟩ := tube δ ε hδ hε
  refine ⟨K,?_⟩
  intro p hp disk hz
  obtain ⟨d,r,hd,hf⟩ := factors p hp
  have hc : p.coeff 0 ≠ 0 := by
    simpa [coeff_zero_eq_eval_zero] using disk 0 (by simp) 0 (by simpa)
  have ev (z : ℂ) : p.eval z = p.leadingCoeff * ∏ i, (z-r i) := by
    have e := congrArg (fun q : ℂ[X] => q.eval z) hf
    simpa [eval_prod] using e
  have dist (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i) : δ ≤ ‖(s:ℂ)-r i‖ := by
    by_contra! h
    apply disk s hs _ h
    rw [ev,prod_eq_zero (mem_univ i) (sub_self _),mul_zero]
  have small := hK d r dist (inverse_moments p d K r hf hc hz)
  let F := fun s : ℝ => ∑ i, log ‖(s:ℂ)-r i‖
  let D := fun s : ℝ => (∑ i, ((s:ℂ)-r i)⁻¹).re
  have nz (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i) : (s:ℂ)-r i ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (dist s hs i))
  have der (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (D s) s := by
    unfold D F
    rw [Complex.re_sum]
    exact HasDerivAt.fun_sum (u := univ)
      (A := fun i (t : ℝ) => log ‖(t:ℂ)-r i‖) (fun i _ => log_one (r i) s (nz s hs i))
  obtain ⟨s,hs,hh⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun s hs => (der s hs).continuousAt.continuousWithinAt)
    (fun s hs => der s (Set.Ioo_subset_Icc_self hs))
  rw [sub_zero,div_one] at hh
  have le : F 1 ≤ F 0 + ε * p.natDegree := by
    rw [← hd]
    have la : D s ≤ ε*d := (Complex.re_le_norm _).trans (small _ (Set.Ioo_subset_Icc_self hs))
    linarith
  have eval (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ‖p.eval (s:ℂ)‖ = ‖p.leadingCoeff‖ * exp (F s) := by
    rw [ev,norm_mul,norm_prod]
    unfold F
    rw [← Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (nz s hs i)),
      exp_log (prod_pos fun i _ => norm_pos_iff.mpr (nz s hs i))]
  have e1 := eval 1 (by simp)
  have e0 := eval 0 (by simp)
  rw [Complex.ofReal_one] at e1
  rw [Complex.ofReal_zero] at e0
  rw [e1,e0,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr le) (norm_nonneg _)

end PortTube
