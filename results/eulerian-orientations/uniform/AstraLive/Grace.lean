import AstraLive.Growth
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Finset
open scoped ComplexConjugate
namespace PortDisk

theorem half (z a : ℂ) (hz : ‖z‖ < 1) :
    ‖1-conj z*a‖ ≤ ‖z-a‖ ↔ 1 ≤ ‖a‖ := by
  have hdiff : ‖1 - conj z * a‖ ^ 2 - ‖z - a‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg z]
  rw [← sq_le_sq₀ (norm_nonneg (1 - conj z * a)) (norm_nonneg (z - a)),
    ← sub_nonpos, hdiff]
  constructor
  · intro h
    apply le_of_not_gt
    intro ha
    have ha2 : 0 < 1 - ‖a‖ ^ 2 := by
      nlinarith [norm_nonneg a]
    exact (not_lt_of_ge h) (mul_pos hz2 ha2)
  · intro ha
    apply mul_nonpos_of_nonneg_of_nonpos hz2.le
    nlinarith

private theorem sum_formula (p : ℂ[X]) (d : ℕ) (r : Fin d → ℂ)
    (hf : p = C p.leadingCoeff * ∏ i, (X-C (r i))) (z : ℂ) (hz : p.eval z ≠ 0) :
    (derivative p).eval z = p.eval z * ∑ i, (z-r i)⁻¹ := by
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
  rw [deriv,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro i _
  have e : (z-r i) * (q i).eval z = p.eval z := by
    simpa using congrArg (fun a : ℂ[X] => a.eval z) (fact i)
  have h0 : z-r i ≠ 0 := left_ne_zero_of_mul (by rw [e]; exact hz)
  rw [← div_eq_mul_inv,eq_div_iff h0,mul_comm,e]

private theorem norm_map (z a : ℂ) (h : z-a ≠ 0) :
    ‖(1-conj z*z)*(z-a)⁻¹ + conj z‖ ≤ 1 ↔ ‖1-conj z*a‖ ≤ ‖z-a‖ := by
  have e : (1-conj z*z)*(z-a)⁻¹ + conj z = (1-conj z*a)/(z-a) := by
    field_simp
    ring
  rw [e,norm_div,div_le_one (norm_pos_iff.mpr h)]

theorem free (p : ℂ[X]) (m : ℕ) (hs : p.Splits)
    (hd : p.natDegree ≤ m)
    (hp : ∀ a : ℂ, ‖a‖ < 1 → p.eval a ≠ 0)
    (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    p.eval z + (w-z) * (derivative p).eval z / m ≠ 0 := by
  have h0 := hp z hz
  by_cases hm : m = 0
  · simpa [hm] using h0
  by_cases eq : z = w
  · subst w
    simpa using h0
  obtain ⟨d,r,hdeg,hf⟩ := PortTube.factors p hs
  let a := 1-conj z*z
  let S := ∑ i, (z-r i)⁻¹
  have each (i) : ‖a*(z-r i)⁻¹ + conj z‖ ≤ 1 := by
    have hr : 1 ≤ ‖r i‖ := by
      by_contra! h
      apply hp _ h
      have he := congrArg (fun g : ℂ[X] => g.eval (r i)) hf
      simp only [eval_mul,eval_prod,eval_C,eval_sub,eval_X] at he
      rw [he,prod_eq_zero (mem_univ i) (sub_self _),mul_zero]
    have hn : z-r i ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hz; linarith)
    exact (norm_map z _ hn).mpr ((half _ _ hz).mpr hr)
  have bd : ‖a*S+(d:ℂ)*conj z‖ ≤ d := by
    have h := (norm_sum_le univ (fun i => a*(z-r i)⁻¹ + conj z)).trans
      (sum_le_sum (fun i _ => each i))
    simpa [S,sum_add_distrib,← mul_sum,nsmul_eq_mul] using h
  have md : (0:ℝ) ≤ (m:ℝ)-d := sub_nonneg.mpr (Nat.cast_le.mpr (hdeg.le.trans hd))
  have b : ‖a*S+(m:ℂ)*conj z‖ ≤ m := by
    have e : a*S+(m:ℂ)*conj z = a*S+(d:ℂ)*conj z + ((m:ℂ)-d)*conj z := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_conj,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg md]
    exact (add_le_add bd (mul_le_of_le_one_right md hz.le)).trans (by linarith)
  intro bad
  have mn : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  rw [sum_formula p d r hf z h0] at bad
  change p.eval z + (w-z)*(p.eval z * S)/m = 0 at bad
  have cs : (z-w)*S = m := by
    apply mul_left_cancel₀ h0
    field_simp at bad
    linear_combination -bad
  have se : S = (m:ℂ)*(z-w)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (sub_ne_zero.mpr eq),mul_comm,cs]
  apply hw.not_ge
  have hw' : ‖a*(z-w)⁻¹ + conj z‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm) : (0:ℝ) < m)
    rw [mul_one]
    rw [se, mul_left_comm a, ← mul_add] at b
    simpa only [norm_mul,Complex.norm_natCast] using b
  exact ((half _ _ hz).mp ((norm_map _ _ (sub_ne_zero.mpr eq)).mp hw'))

end PortDisk
