import AstraLive.Straightening
import Mathlib.Algebra.Polynomial.Eval.Coeff

open MvPolynomial Finset

theorem Amrr.specialize (n : ℕ) (K : MvPolynomial (Fin n) ℤ)
    (halt : ∀ i j : Fin n, i ≠ j → rename (Equiv.swap i j) K = -K) :
    let x : Fin n → MvPolynomial (Fin n) ℤ := X
    let a := fun i => 1 + x i + x i ^ 2
    let e := Finsupp.equivFunOnFinite.symm (fun i : Fin n => 2 * i.val)
    (K * ∏ j : Fin n, (1 + x j) ^ j.val).coeff e =
      (K * ∏ j : Fin n, ((1 - x j ^ 2) *
        ∏ i ∈ univ.filter (fun i => i < j), (a j - x j ^ 2 * a i))).coeff e := by
  intro x a e
  let f := Int.castRingHom ℚ
  have hK (i j : Fin n) (hne : i ≠ j) :
      rename (Equiv.swap i j) (MvPolynomial.map f K) = -(MvPolynomial.map f K) := by
    rw [← map_rename, halt i j hne, map_neg]
  have h := Amrr.straightening n 2 0 (by decide)
    (1 + Polynomial.X + Polynomial.X ^ 2) 1 (fun _ => 1) (MvPolynomial.map f K) hK
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X,
    Polynomial.eval₂_pow, map_one, mul_one, one_mul, add_sub_cancel_right, zero_add] at h
  apply (Int.cast_injective (α := ℚ))
  change f _ = f _
  rw [← coeff_map, ← coeff_map]
  simp only [x, a, map_mul, map_prod, map_add, map_sub, map_one, map_X, map_pow]
  exact h.symm
