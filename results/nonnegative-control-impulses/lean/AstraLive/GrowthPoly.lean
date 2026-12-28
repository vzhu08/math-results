import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Basic

namespace NonnegativeControl
open Polynomial

theorem growth_taylor (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ (P : Polynomial ℂ), P.natDegree ≤ n → ∀ x : ℝ,
      (∀ z ∈ P.roots, R ≤ |x-z.re|) → ∀ j : ℕ, 0 < j →
      ‖(Polynomial.taylor (x:ℂ) P).coeff j‖ ≤ η * ‖P.eval (x:ℂ)‖ := by
  induction n generalizing η with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro P hP x _ j hj
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), norm_zero]
    exact mul_nonneg hη.le (norm_nonneg _)
  | succ n ih =>
    let ε := min 1 (η/2)
    have he : 0 < ε := lt_min one_pos (half_pos hη)
    obtain ⟨R,hR,hbound⟩ := ih he
    refine ⟨max R (2/η), lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
    intro P hP x hfar j hj
    have far (z) (hz : z ∈ P.roots) := (le_max_left _ _).trans (hfar z hz)
    have he' : ε ≤ η/2 := min_le_right _ _
    by_cases hl : P.natDegree ≤ n
    · exact (hbound P hl x far j hj).trans
        (mul_le_mul_of_nonneg_right (he'.trans (half_le_self hη.le)) (norm_nonneg _))
    have hp : P ≠ 0 := by rintro rfl; simp at hl
    have hd : P.degree ≠ 0 := by
      rw [degree_eq_natDegree hp]
      exact_mod_cast (show P.natDegree ≠ 0 by omega)
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hd
    have hx : 2/η ≤ ‖(x:ℂ) - z‖ := by
      refine (le_max_right _ _).trans ((hfar z ((mem_roots hp).mpr hz)).trans ?_)
      simpa using Complex.abs_re_le_norm ((x:ℂ)-z)
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr hz
    have hq : Q ≠ 0 := right_ne_zero_of_mul hp
    rw [natDegree_mul (X_sub_C_ne_zero z) hq, natDegree_X_sub_C] at hP
    have hfarQ (w) (hw : w ∈ Q.roots) : R ≤ |x-w.re| := by
      apply far
      rw [roots_mul hp]
      exact Multiset.mem_add.mpr (Or.inr hw)
    have hqbound := hbound Q (by omega) x hfarQ
    obtain _|j := j
    · omega
    have prev : ‖(taylor (x:ℂ) Q).coeff j‖ ≤ ‖Q.eval (x:ℂ)‖ := by
      by_cases hj0 : j = 0
      · rw [hj0, taylor_coeff_zero]
      · exact (hqbound j (Nat.pos_of_ne_zero hj0)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
    have cur : ‖(taylor (x:ℂ) Q).coeff (j+1)‖ ≤ η/2 * ‖Q.eval (x:ℂ)‖ :=
      (hqbound _ (Nat.succ_pos _)).trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
    have ht : taylor (x:ℂ) (X - C z) = X + C ((x:ℂ) - z) := by
      rw [map_sub, taylor_X, taylor_C, map_sub, add_sub_assoc]
    rw [taylor_mul, ht, add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
      eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine (add_le_add prev (mul_le_mul_of_nonneg_left cur (norm_nonneg _))).trans ?_
    have heq := (div_le_iff₀ hη).mp hx
    nlinarith [mul_le_mul_of_nonneg_right heq (norm_nonneg (Q.eval (x:ℂ)))]

theorem growth_near (n : ℕ) {η H : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ (P : Polynomial ℂ), P.natDegree ≤ n → ∀ x : ℝ,
      (∀ z ∈ P.roots, R ≤ |x-z.re|) → ∀ y : ℝ, |y| ≤ H →
      ‖P.eval ((x:ℂ)+y) - P.eval (x:ℂ)‖ ≤ η * ‖P.eval (x:ℂ)‖ := by
  let S := ∑ j ∈ Finset.range n, |H|^(j+1)
  have hS : 0 < S+1 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => by positivity) one_pos
  let ε := η / (S+1)
  have he : 0 < ε := div_pos hη hS
  obtain ⟨R,hR,hcoeff⟩ := growth_taylor n he
  refine ⟨R,hR,?_⟩
  intro P hP x hx y hy
  have hdeg : (taylor (x:ℂ) P).natDegree < n+1 := by
    rw [natDegree_taylor]
    omega
  rw [add_comm (x:ℂ), ← taylor_eval, eval_eq_sum_range' hdeg, Finset.sum_range_succ',
    taylor_coeff_zero, pow_zero, mul_one, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, ε * ‖P.eval (x:ℂ)‖ * |H|^(i+1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hcoeff P hP x hx (i+1) (Nat.succ_pos i))
        (pow_le_pow_left₀ (abs_nonneg _) (hy.trans (le_abs_self _)) _)
        (by positivity) (by positivity)
    _ = ε * ‖P.eval (x:ℂ)‖ * S := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * ‖P.eval (x:ℂ)‖ * (S+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by rw [mul_right_comm, show ε * (S+1) = η from div_mul_cancel₀ η hS.ne']

end NonnegativeControl
