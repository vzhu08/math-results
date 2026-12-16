import AstraLive.OddRunEuler
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace YoungRuns

open scoped BigOperators
open Polynomial

variable {K : Type*} [Field K]

private theorem coeff_euler (F : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (euler F) = (n : K) * PowerSeries.coeff n F := by
  cases n with
  | zero =>
    rw [euler, ← pow_one (PowerSeries.X : PowerSeries K), PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by decide)]
    simp
  | succ n =>
    rw [euler, ← pow_one (PowerSeries.X : PowerSeries K), PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_derivative, mul_comm]
    simp

private theorem coeff_iter_euler (F : PowerSeries K) (n k : ℕ) :
    PowerSeries.coeff n ((euler^[k]) F) = (n : K) ^ k * PowerSeries.coeff n F := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ', mul_assoc]

theorem coeff_evalEuler (p : Polynomial K) (F : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (evalEuler p F) = p.eval (n : K) * PowerSeries.coeff n F := by
  rw [evalEuler, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul, map_sum]
  simp only [PowerSeries.coeff_smul, coeff_iter_euler, smul_eq_mul, mul_assoc]

private theorem affine_comp_ne_zero {p : Polynomial K} (hp : p ≠ 0)
    {a : K} (ha : a ≠ 0) (b : K) : p.comp (C a * X + C b) ≠ 0 := by
  intro hz
  rcases Polynomial.comp_eq_zero_iff.mp hz with hz | ⟨_, he⟩
  · exact hp hz
  have hlin : (C a * X : Polynomial K).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  have hdeg : (C a * X + C b : Polynomial K).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, hlin]
    simp [hlin]
  rw [he, Polynomial.natDegree_C] at hdeg
  omega

private noncomputable def cutoff (K : Type*) [Field K] (M : ℕ) : Polynomial K :=
  ∏ m ∈ Finset.range M, (X - C (m : K))

private theorem cutoff_ne_zero (M : ℕ) : cutoff K M ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m _ => (monic_X_sub_C (m : K)).ne_zero

private theorem cutoff_eval_zero {n M : ℕ} (hn : n < M) :
    (cutoff K M).eval (n : K) = 0 := by
  rw [cutoff, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)

/-- A recurrence on a tail gives a nonzero, homogeneous formal Euler equation for
the stretched series. The Euler polynomial with roots at the finitely many
early indices kills the defect. Its argument shifts when moved past a monomial. -/
theorem recurrence_to_stretched_euler [CharZero K] (a : ℕ → K) {d : ℕ}
    (hd : 0 < d) (h : EventuallyPRecursive a) :
    ∃ (r : ℕ) (q : ℕ → Polynomial K), (∃ i ≤ r, q i ≠ 0) ∧
      (∑ i ∈ Finset.range (r + 1), PowerSeries.X ^ (d * (r - i)) *
        evalEuler (q i) (stretch d a)) = 0 := by
  obtain ⟨N, r, p, ⟨j, hj, hpol⟩, hrec⟩ := h
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  let Q := cutoff K (d * (N + r))
  let shift (i : ℕ) := d * (r - i)
  let q (i : ℕ) :=
    Q.comp (C 1 * X + C (shift i : K)) *
    (p i).comp (C (d : K)⁻¹ * X + C (-(i : K)))
  refine ⟨r, q, ⟨j, hj, mul_ne_zero
    (affine_comp_ne_zero (cutoff_ne_zero _) one_ne_zero _)
    (affine_comp_ne_zero hpol (inv_ne_zero hdK) _)⟩, ?_⟩
  ext n
  simp only [map_sum, map_zero, PowerSeries.coeff_X_pow_mul', coeff_evalEuler,
    stretch, PowerSeries.coeff_mk]
  change (∑ i ∈ Finset.range (r + 1),
    if shift i ≤ n then
      (q i).eval ((n - shift i : ℕ) : K) *
        (if d ∣ n - shift i then a ((n - shift i) / d) else 0)
    else 0) = 0
  have term (i : ℕ) (hs : shift i ≤ n) :
      (q i).eval ((n - shift i : ℕ) : K) =
      Q.eval (n : K) * (p i).eval ((d : K)⁻¹ * ((n - shift i : ℕ) : K) - i) := by
    simp [q, eval_comp, Nat.cast_sub hs, sub_eq_add_neg]
  by_cases hcut : n < d * (N + r)
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hs : shift i ≤ n
    · rw [ite_eq_left hs, term i hs, cutoff_eval_zero hcut, zero_mul, zero_mul]
    · rw [ite_eq_right hs]
  by_cases hdvd : d ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    have hn : N + r ≤ m := Nat.le_of_mul_le_mul_left (Nat.le_of_not_gt hcut) hd
    have summand (i : ℕ) (hi : i ∈ Finset.range (r + 1)) :
        (if shift i ≤ d * m then
          (q i).eval ((d * m - shift i : ℕ) : K) *
            (if d ∣ d * m - shift i then a ((d * m - shift i) / d) else 0)
          else 0) =
        Q.eval ((d * m : ℕ) : K) * ((p i).eval ((m - r : ℕ) : K) * a (m - r + i)) := by
      have hi' : i ≤ r := by simpa using hi
      have hs : shift i ≤ d * m := Nat.mul_le_mul_left d (by omega)
      have he : d * m - shift i = d * (m - r + i) := by
        dsimp [shift]
        rw [← Nat.mul_sub]
        congr 1
        omega
      rw [ite_eq_left hs, term i hs, he, ite_eq_left (dvd_mul_right d _),
        Nat.mul_div_cancel_left _ hd,
        mul_assoc]
      congr 3
      rw [Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hdK, one_mul,
        Nat.cast_add, add_sub_cancel_right]
    rw [Finset.sum_congr rfl summand, ← Finset.mul_sum, hrec (m - r) (by omega), mul_zero]
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hs : shift i ≤ n
    · have hnd : ¬ d ∣ n - shift i := by
        intro hsub
        exact hdvd (Nat.sub_add_cancel hs ▸ dvd_add hsub (dvd_mul_right d (r - i)))
      rw [ite_eq_left hs, ite_eq_right hnd, mul_zero]
    · rw [ite_eq_right hs]

end YoungRuns
