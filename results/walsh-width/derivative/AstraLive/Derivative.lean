import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Polynomial

theorem WalshWidth.derivative_aux
    {K I J : Type*} [Field K] [Fintype I]
    (B : I → J → Polynomial K) (g : J → Polynomial K)
    (indep : LinearIndependent K (fun i : I => fun j : J => (B i j).eval 0))
    (vanish : ∀ j, (g j).eval 0 = 0)
    (q : Polynomial K) (hq : q ≠ 0) (p : I → Polynomial K)
    (rel : ∀ j, q * g j = ∑ i : I, p i * B i j) :
    (fun j : J => (derivative (g j)).eval 0) ∈
      Submodule.span K (Set.range (fun i : I => fun j : J => (B i j).eval 0)) := by
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q p with
  | ind n ih =>
    -- Specialization and independence force every numerator to vanish at zero.
    have hp : ∀ i, (p i).eval 0 = 0 := by
      apply Fintype.linearIndependent_iff.mp indep (fun i => (p i).eval 0)
      funext j
      have h := congrArg (eval 0) (rel j).symm
      simp only [eval_finsetSum, eval_mul, vanish, mul_zero] at h
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    by_cases hq0 : q.eval 0 = 0
    · -- Cancel one common factor X, preserving the same matrix and column.
      obtain ⟨q', hqe⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero q).trans hq0)
      have hnz : q' ≠ 0 := fun h => hq (by rw [hqe, h, mul_zero])
      have hlt : q'.natDegree < n := by
        rw [← hdeg, hqe, natDegree_X_mul hnz]
        exact Nat.lt_succ_self _
      have hd (i : I) : ∃ t, p i = X * t :=
        X_dvd_iff.mpr ((coeff_zero_eq_eval_zero (p i)).trans (hp i))
      let p' := fun i => Classical.choose (hd i)
      have he (i : I) : p i = X * p' i := Classical.choose_spec (hd i)
      have hr (j : J) : q' * g j = ∑ i : I, p' i * B i j := by
        apply mul_left_cancel₀ (X_ne_zero (R := K))
        rw [← mul_assoc, ← hqe, rel, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [he i, mul_assoc]
      exact ih _ hlt q' hnz p' hr rfl
    · -- Differentiate only once the denominator is a unit at zero.
      have hder : q.eval 0 • (fun j : J => (derivative (g j)).eval 0) =
          ∑ i : I, (derivative (p i)).eval 0 • (fun j : J => (B i j).eval 0) := by
        funext j
        have h := congrArg (fun t : Polynomial K => (derivative t).eval 0) (rel j)
        simp only [derivative_sum, derivative_mul, eval_finsetSum, eval_add, eval_mul,
          vanish, hp, mul_zero, zero_mul, zero_add, add_zero] at h
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
      apply (Submodule.smul_mem_iff _ hq0).mp
      rw [hder]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
