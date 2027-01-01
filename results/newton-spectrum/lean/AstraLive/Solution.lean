import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Polynomial

theorem NewtonGrid.spectrum {K : Type} [Field K]
    (x a t A B C' : ℕ → K) (p : ℕ → Polynomial K)
    (hx : Function.Injective x) (ha : ∀ n, A n ≠ 0) (hc : ∀ n, C' n ≠ 0)
    (ht : ∀ k, t (k+1) ≠ 0)
    (p0 : p 0 = 1)
    (ps : ∀ k, C (t (k+1)) * p (k+1) = (X - C (x k)) * p k)
    (row : ∀ n k, A n * (p k).eval (x (n+2)) + B n * (p k).eval (x (n+1)) +
        C' n * (p k).eval (x n) =
        a k * (p k).eval (x (n+1)) + (if k = 0 then 0 else (p (k-1)).eval (x (n+1)))) :
    ∃ u v : K, ∀ n : ℕ, x (n+2) + x n = u * x (n+1) + v := by
  have finish (D N W : Polynomial K) (dn : D ≠ 0)
      (dD : D.natDegree ≤ 4) (dW : W.natDegree ≤ 9)
      (eqn : N^5 = D^4 * W)
      (d : ∀ n : ℕ, aeval (x (n+1)) D ≠ 0)
      (eN : ∀ n : ℕ, aeval (x (n+1)) N = aeval (x (n+1)) D * (x (n+2) + x n)) :
      ∃ u v : K, ∀ n : ℕ, x (n+2) + x n = u * x (n+1) + v := by
    have divi : D ∣ N := by
      classical
      letI := EuclideanDomain.gcdMonoid (Polynomial K)
      let g := gcd N D
      let r := N / g
      let s := D / g
      have gd : g ∣ D := gcd_dvd_right _ _
      have gn : g ≠ 0 := ne_zero_of_dvd_ne_zero dn gd
      have er : g * r = N := EuclideanDomain.mul_div_cancel' gn (gcd_dvd_left _ _)
      have es : g * s = D := EuclideanDomain.mul_div_cancel' gn gd
      have cop : IsCoprime r s := isCoprime_div_gcd_div_gcd dn
      have eq : r^5 * D = s^5 * W := by
        apply mul_left_cancel₀ (pow_ne_zero 5 gn)
        rw [← mul_assoc, ← mul_assoc (g^5) (s^5), ← mul_pow, ← mul_pow, er, es, eqn]
        ring
      have dv : s^5 ∣ D := (IsCoprime.pow cop.symm).dvd_of_dvd_mul_left
        (show s^5 ∣ r^5 * D from ⟨W, eq⟩)
      have ds := (natDegree_le_of_dvd dv dn).trans dD
      rw [natDegree_pow] at ds
      have cs := eq_C_of_natDegree_eq_zero (show s.natDegree = 0 by omega)
      have nz : s.coeff 0 ≠ 0 := by
        intro h
        rw [h, map_zero] at cs
        exact dn (es.symm.trans (by rw [cs, mul_zero]))
      have su : IsUnit s := by rw [cs]; exact (isUnit_iff_ne_zero.mpr nz).map C
      rw [← es, ← er]
      exact mul_dvd_mul_left g su.dvd
    obtain ⟨R, eR⟩ := divi
    have dR : R.natDegree ≤ 1 := by
      by_cases hr : R = 0
      · simp [hr]
      have w : D * R^5 = W := by
        apply mul_left_cancel₀ (pow_ne_zero 4 dn)
        rw [← eqn, eR]
        ring
      rw [← w, natDegree_mul dn (pow_ne_zero 5 hr), natDegree_pow] at dW
      omega
    refine ⟨R.coeff 1, R.coeff 0, ?_⟩
    intro n
    have h := eN n
    rw [eR, map_mul] at h
    have hh := mul_left_cancel₀ (d n) h
    rw [← hh]
    exact (congrArg (aeval (x (n+1))) (eq_X_add_C_of_natDegree_le_one dR)).trans (by simp)
  simp only [← coe_aeval_eq_eval] at row
  have pd (k : ℕ) : (p k).natDegree ≤ k := by
    induction k with
    | zero => simp [p0]
    | succ k ih =>
      rw [← natDegree_C_mul (ht k), ps]
      exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C]; omega)
  let F (j k n : ℕ) := A n * (x (n+2)^j * aeval (x (n+2)) (p k)) +
      B n * (x (n+1)^j * aeval (x (n+1)) (p k)) + C' n * (x n^j * aeval (x n) (p k))
  have ex (j k : ℕ) : ∃ Q : Polynomial K, Q.natDegree ≤ j+k ∧
      ∀ n : ℕ, aeval (x (n+1)) Q = F j k n := by
    induction j generalizing k with
    | zero =>
      refine ⟨C (a k) * p k + (if k = 0 then 0 else p (k-1)), ?_, ?_⟩
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_mul_le.trans (by rw [natDegree_C, Nat.zero_add, Nat.zero_add]; exact pd k)
        · split
          · simp
          · exact (pd (k-1)).trans (by omega)
      · intro n
        simp only [F, pow_zero, one_mul, row, map_add, map_mul, aeval_C]
        split <;> simp
    | succ j ih =>
      obtain ⟨Q, hQ, eQ⟩ := ih k
      obtain ⟨R, hR, eR⟩ := ih (k+1)
      refine ⟨C (t (k+1)) * R + C (x k) * Q, ?_, ?_⟩
      · apply natDegree_add_le_of_degree_le <;> apply natDegree_mul_le.trans <;> rw [natDegree_C] <;> omega
      · intro n
        have e (i : ℕ) := congrArg (fun f : Polynomial K => aeval (x i) f) (ps k)
        simp only [map_mul, map_sub, aeval_X, aeval_C] at e
        simp only [map_add, map_mul, aeval_C, eR, eQ, F, pow_succ]
        linear_combination A n * x (n+2)^j * e (n+2) + B n * x (n+1)^j * e (n+1) + C' n * x n^j * e n
  let Q (j : ℕ) := (ex j 0).choose
  have dQ (j : ℕ) : (Q j).natDegree ≤ j := (ex j 0).choose_spec.1
  have eQ (j n : ℕ) : aeval (x (n+1)) (Q j) = F j 0 n := (ex j 0).choose_spec.2 n
  let T (j : ℕ) := Q (j+1) - X * Q j
  let b (n : ℕ) := A n * (x (n+2) - x (n+1))
  let c (n : ℕ) := C' n * (x n - x (n+1))
  have dT (j : ℕ) : (T j).natDegree ≤ j+1 := by
    apply le_trans (natDegree_sub_le _ _)
    apply max_le (dQ (j+1))
    apply natDegree_mul_le.trans
    rw [natDegree_X, add_comm]
    exact Nat.add_le_add_right (dQ j) 1
  have eT (j n : ℕ) : aeval (x (n+1)) (T j) =
      b n * x (n+2)^j + c n * x n^j := by
    simp only [T, map_sub, map_mul, aeval_X, eQ, F, p0, map_one, b, c, pow_succ]
    ring
  let H (i j : ℕ) := T i * T (j+1) - T (i+1) * T j
  have dH (i j : ℕ) : (H i j).natDegree ≤ i+j+3 := by
    apply le_trans (natDegree_sub_le _ _)
    have h1 := dT i
    have h2 := dT (i+1)
    have h3 := dT j
    have h4 := dT (j+1)
    apply max_le <;> apply natDegree_mul_le.trans <;> omega
  let D := H 0 1
  let N := H 0 2
  let W := H 0 6 + C 4 * H 1 5 + C 5 * H 2 4
  have dD : D.natDegree ≤ 4 := dH 0 1
  have dW : W.natDegree ≤ 9 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le (dH 0 6)
      exact natDegree_mul_le.trans (by rw [natDegree_C, Nat.zero_add]; exact dH 1 5)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, Nat.zero_add]; exact dH 2 4)
  clear pd eQ row p0 ps ht
  have d (n : ℕ) : aeval (x (n+1)) D ≠ 0 := by
    have e : aeval (x (n+1)) D = b n * c n * (x (n+2) - x n)^2 := by
      simp only [D, H, map_sub, map_mul, eT]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (ha n) (sub_ne_zero.mpr (hx.ne (by omega))))
      (mul_ne_zero (hc n) (sub_ne_zero.mpr (hx.ne (by omega)))))
      (pow_ne_zero _ (sub_ne_zero.mpr (hx.ne (by omega))))
  have dn : D ≠ 0 := by
    intro h
    exact d 0 (by rw [h, map_zero])
  have eN (n : ℕ) : aeval (x (n+1)) N = aeval (x (n+1)) D * (x (n+2) + x n) := by
    simp only [N, D, H, map_sub, map_mul, eT]
    ring
  have eW (n : ℕ) : aeval (x (n+1)) W = aeval (x (n+1)) D * (x (n+2) + x n)^5 := by
    simp only [W, D, H, map_sub, map_mul, map_add, aeval_C, eT, Algebra.algebraMap_self_apply]
    ring
  have eqn : N^5 = D^4 * W := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : ℕ => x (n+1)) :=
      fun _ _ h => Nat.succ.inj (hx h)
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_setOf_eq, ← coe_aeval_eq_eval, map_mul, map_pow, eN, eW]
    ring
  exact finish D N W dn dD dW eqn d eN
