import AstraLive.EdgeCard
import AstraLive.EdgeTrace
import Mathlib.Tactic.Ring

open Polynomial Matrix

theorem GraphPolynomial.edgeDeckCoefficients :
    ∀ n : ℕ, 0 < n →
    let V := Fin n
    let M := Matrix V V ℤ
    let simple := fun A : M =>
      (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1)
    let edges := fun A : M =>
      (Finset.univ : Finset (V × V)).filter fun e => e.1 < e.2 ∧ A e.1 e.2 = 1
    let del := fun (A : M) (e : V × V) => Matrix.of fun i j =>
      if (i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1) then 0 else A i j
    let pin := fun (A : M) (e : V × V) => Matrix.of fun i j =>
      if i = e.1 ∨ j = e.1 ∨ i = e.2 ∨ j = e.2 then 0 else A i j
    let deck := fun (A : M) (f : M → V × V → M) =>
      (edges A).val.map fun e => Matrix.charpoly (f A e)
    (∀ A : M, simple A →
      Polynomial.X ^ 2 * (deck A del).sum + (deck A pin).sum =
        Polynomial.X ^ 2 * (Polynomial.X * Polynomial.derivative (Matrix.charpoly A) +
        (((edges A).card : Polynomial ℤ) - (n : Polynomial ℤ)) * Matrix.charpoly A)) ∧
    (∀ A B : M, simple A → simple B →
      deck A del = deck B del → deck A pin = deck B pin →
        (∀ k : ℕ, k + (edges A).card ≠ n →
          (Matrix.charpoly A).coeff k = (Matrix.charpoly B).coeff k) ∧
        (n < (edges A).card → Matrix.charpoly A = Matrix.charpoly B)) := by
  intro n hn V M simple edges del pin deck
  have hdeck (A : M) (hA : simple A) :
      X ^ 2 * (deck A del).sum + (deck A pin).sum =
        X ^ 2 * (X * derivative A.charpoly +
          (((edges A).card : Polynomial ℤ) - (n : Polynomial ℤ)) * A.charpoly) := by
    have hsum (f : M → V × V → M) :
        (deck A f).sum = ∑ e ∈ edges A, (f A e).charpoly := rfl
    have hcard (e : V × V) (he : e ∈ edges A) :
        X ^ 2 * (del A e).charpoly + (pin A e).charpoly =
        X ^ 2 * (A.charpoly + ((adjugate A.charmatrix) e.2 e.1 +
          (adjugate A.charmatrix) e.1 e.2)) := by
      rw [← add_assoc]
      exact GraphPolynomial.edgeCard n hn A hA e he
    have htr :
        (∑ e ∈ edges A, ((adjugate A.charmatrix) e.2 e.1 + (adjugate A.charmatrix) e.1 e.2)) =
        X * derivative A.charpoly - (n : Polynomial ℤ) * A.charpoly :=
      GraphPolynomial.edgeTrace n hn A hA
    rw [hsum del, hsum pin, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl hcard, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, htr]
    ring
  refine ⟨hdeck, ?_⟩
  intro A B hA hB hdel hpin
  have hm : (edges A).card = (edges B).card := by
    have h := congrArg Multiset.card hdel
    simpa only [deck, Multiset.card_map, Finset.card_val] using h
  have he := (hdeck A hA).symm
  rw [hdel, hpin, hdeck B hB, ← hm] at he
  have he' := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) he
  have hcoeff (p : Polynomial ℤ) (k m : ℕ) :
      (X * derivative p + ((m : Polynomial ℤ) - (n : Polynomial ℤ)) * p).coeff k =
        ((k : ℤ) + m - n) * p.coeff k := by
    rw [sub_mul, coeff_add, coeff_sub, coeff_natCast_mul, coeff_natCast_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero]
      ring
    | succ k =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  have hk (k : ℕ) (h : k + (edges A).card ≠ n) : A.charpoly.coeff k = B.charpoly.coeff k := by
    have hp : (k : ℤ) + (edges A).card - n ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast h
    have hpk := congrArg (fun p : Polynomial ℤ => p.coeff k) he'
    rw [hcoeff, hcoeff] at hpk
    exact mul_left_cancel₀ hp hpk
  exact ⟨hk, fun h => AddMonoidAlgebra.ext (Finsupp.ext fun k => hk k (by omega))⟩
