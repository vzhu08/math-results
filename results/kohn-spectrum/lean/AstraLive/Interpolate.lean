import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace Kohn
open Polynomial

private theorem prime_poly {ι : Type} [Fintype ι] {k u N : ℕ}
    (hk : 0 < k) (hu : u.Coprime k) (C : ι → ℂ) (R : ι → ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → Nat.ModEq k p u →
      (∑ i, C i * (p : ℂ) ^ R i) = 0) :
    (∑ i, Polynomial.C (C i) * X ^ R i) = 0 := by
  have hinf : Set.Infinite {p : ℕ | p.Prime ∧ N < p ∧ Nat.ModEq k p u} := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨p, hgt, hp, hu'⟩ := Nat.forall_exists_prime_gt_and_modEq (max N n) hk.ne' hu
    exact ⟨p, ⟨hp, (le_max_left N n).trans_lt hgt, hu'⟩, (le_max_right N n).trans_lt hgt⟩
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (hinf.image (Nat.cast_injective (R := ℂ)).injOn).mono ?_
  rintro x ⟨p, ⟨hp, hN, hpu⟩, rfl⟩
  simpa only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X] using h p hp hN hpu

theorem prime_interp {ι : Type} [Fintype ι] {k u N : ℕ}
    (hk : 0 < k) (hu : u.Coprime k) (C : ι → ℂ) (R : ι → ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → Nat.ModEq k p u →
      (∑ i, C i * (p : ℂ) ^ R i) = 0) (r : ℕ) :
    (∑ i, if R i = r then C i else 0) = 0 := by
  have hr := congrArg (fun P : ℂ[X] => P.coeff r) (prime_poly hk hu C R h)
  simpa only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, eq_comm] using hr

theorem prime_eval {ι : Type} [Fintype ι] {k u N : ℕ}
    (hk : 0 < k) (hu : u.Coprime k) (C : ι → ℂ) (R : ι → ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → Nat.ModEq k p u →
      (∑ i, C i * (p : ℂ) ^ R i) = 0) (x : ℂ) :
    (∑ i, C i * x ^ R i) = 0 := by
  have hx := congrArg (Polynomial.eval x) (prime_poly hk hu C R h)
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero] using hx

end Kohn
