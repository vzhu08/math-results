module

public import Hager.Basic

@[expose] public section

namespace Hager
open Polynomial Finset MeasureTheory

/-- The rightmost quadrature weight is at least the distance from its node to one. -/
theorem extreme_weight {n : ℕ} {t w : Fin n → ℝ} (ht : Function.Injective t)
    (hb : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) (he : Exact t w (2*n-1))
    (j : Fin n) (hj : ∀ i, t i ≤ t j) : 1 - t j ≤ w j := by
  classical
  let s : Finset (Fin n) := univ.erase j
  let f (i : Fin n) : ℝ[X] := C ((t j - t i)⁻¹) * (X - C (t i))
  let p : ℝ[X] := ∏ i ∈ s, f i
  have hpos (i : Fin n) (hi : i ∈ s) : 0 < t j - t i :=
    sub_pos.mpr (lt_of_le_of_ne (hj i) (fun h => (mem_erase.mp hi).1 (ht h)))
  have heval (x : ℝ) : p.eval x = ∏ i ∈ s, (x - t i) / (t j - t i) := by
    simp only [p, f, eval_prod, eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv, mul_comm]
  have hself : p.eval (t j) = 1 := by
    rw [heval]
    exact prod_eq_one fun i hi => div_self (ne_of_gt (hpos i hi))
  have hother (i : Fin n) (hi : i ≠ j) : p.eval (t i) = 0 := by
    rw [heval]
    exact prod_eq_zero (i := i) (by simp [s, hi]) (by simp)
  have hdegree : p.natDegree ≤ n - 1 := by
    calc
      p.natDegree ≤ ∑ i ∈ s, (f i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i ∈ s, 1 := sum_le_sum fun i _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le (t i))
      _ = n - 1 := by simp [s]
  let q : ℝ[X] := p^2
  have hqdegree : q.natDegree ≤ 2*n-1 := by
    simp only [q, natDegree_pow]
    omega
  have hintegral : (∫ x in (-1 : ℝ)..1, q.eval x) = w j := by
    rw [he q hqdegree, sum_eq_single j]
    · simp [q, hself]
    · intro i _ hi
      simp [q, hother i hi]
    · simp
  have hlarge (x : ℝ) (hx : t j ≤ x) : 1 ≤ q.eval x := by
    have hp : 1 ≤ p.eval x := by
      rw [heval]
      apply one_le_prod₀
      intro i hi
      exact (le_div_iff₀ (hpos i hi)).2 (by simpa using sub_le_sub_right hx (t i))
    simpa [q] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by positivity) hp 2
  have hcont : Continuous (fun x : ℝ => q.eval x) := q.differentiable.continuous
  have hnonneg (x : ℝ) : 0 ≤ q.eval x := by
    simp only [q, eval_pow]
    exact sq_nonneg _
  calc
    1 - t j = ∫ _ in t j..(1 : ℝ), (1 : ℝ) := by simp
    _ ≤ ∫ x in t j..(1 : ℝ), q.eval x :=
      intervalIntegral.integral_mono_on (hb j).2 intervalIntegrable_const
        (hcont.intervalIntegrable _ _) (fun x hx => hlarge x hx.1)
    _ ≤ ∫ x in (-1 : ℝ)..1, q.eval x :=
      intervalIntegral.integral_mono_interval (hb j).1 (hb j).2 le_rfl
        (Filter.Eventually.of_forall hnonneg) (hcont.intervalIntegrable _ _)
    _ = w j := hintegral

end Hager
