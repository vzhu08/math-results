import AstraLive.LocalEuler
import AstraLive.OddRunEulerProof
import Mathlib.Data.Nat.Factorial.BigOperators

namespace YoungRuns

open scoped BigOperators
open Polynomial

variable {K : Type*} [Field K]

private theorem falling_monic (k : ℕ) : (fallingEuler K k).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (j : K)

private theorem falling_degree (k : ℕ) : (fallingEuler K k).natDegree = k := by
  rw [fallingEuler, natDegree_prod_of_monic (Finset.range k) (fun j => X - C (j : K))
    (fun j _ => monic_X_sub_C (j : K))]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_id]

private theorem falling_top_coeff (k : ℕ) : (fallingEuler K k).coeff k = 1 := by
  have h := falling_monic (K := K) k
  change (fallingEuler K k).coeff (fallingEuler K k).natDegree = 1 at h
  rwa [falling_degree] at h

theorem eval_fallingEuler (F : PowerSeries K) (k : ℕ) :
    evalEuler (fallingEuler K k) F = PowerSeries.X ^ k * (PowerSeries.derivative^[k]) F := by
  ext n
  rw [coeff_evalEuler, PowerSeries.coeff_X_pow_mul', fallingEuler, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, PowerSeries.coeff_iterate_derivative, Nat.sub_add_cancel hk,
      Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    congr 1
    rw [← Finset.prod_range_reflect (fun i : ℕ => ((n - k + 1 + i : ℕ) : K)) k]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : n - k + 1 + (k - 1 - j) = n - j := by omega
    rw [he, Nat.cast_sub (by omega : j ≤ n)]
  · rw [ite_eq_right hk]
    rw [Finset.prod_eq_zero (i := n) (Finset.mem_range.mpr (by omega)) (sub_self _), zero_mul]

private theorem local_coefficient_ne_zero (center : K) {r k : ℕ} {a : ℕ → Polynomial K}
    (ha : a k ≠ 0) : localCoefficient center r a k ≠ 0 := by
  unfold localCoefficient
  apply mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (pow_ne_zero _ X_ne_zero))
  intro h
  have hundo : (C center - X : Polynomial K).comp (C center - X) = X := by
    simp [sub_comp]
  apply ha
  have hh := congrArg (fun p : Polynomial K => p.comp (C center - X)) h
  change ((a k).comp (C center - X)).comp (C center - X) =
    (0 : Polynomial K).comp (C center - X) at hh
  rwa [comp_assoc, hundo, comp_X, zero_comp] at hh

/-- After rewriting in an affine local coordinate, divide out the first
common power of the coordinate. The resulting indicial polynomial is nonzero.
This statement concerns the polynomial coefficients of the operator. -/
theorem local_euler_indicial (center : K) (r : ℕ) (a : ℕ → Polynomial K)
    (ha : ∃ k ≤ r, a k ≠ 0) :
    ∃ m : ℕ,
      (∀ n < m, ∀ k ≤ r, (localCoefficient center r a k).coeff n = 0) ∧
      (∑ k ∈ Finset.range (r + 1),
        C ((localCoefficient center r a k).coeff m) * fallingEuler K k) ≠ 0 := by
  classical
  let b := localCoefficient center r a
  have hex : ∃ n : ℕ, ∃ k ≤ r, (b k).coeff n ≠ 0 := by
    obtain ⟨k, hk, hka⟩ := ha
    by_contra! h
    apply local_coefficient_ne_zero center hka
    ext n
    simpa only [coeff_zero] using h n k hk
  let m := Nat.find hex
  obtain ⟨j, hj, hjb⟩ := Nat.find_spec hex
  refine ⟨m, ?_, ?_⟩
  · intro n hn k hk
    by_contra hb
    exact Nat.find_min hex hn ⟨k, hk, hb⟩
  · let s := (Finset.range (r + 1)).filter fun k => (b k).coeff m ≠ 0
    have hs : s.Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hjb⟩⟩
    let k := s.max' hs
    have hk := Finset.mem_filter.mp (s.max'_mem hs : k ∈ s)
    intro hz
    have hc := congrArg (fun p : Polynomial K => p.coeff k) hz
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hc
    rw [Finset.sum_eq_single k] at hc
    · rw [falling_top_coeff, mul_one] at hc
      exact hk.2 hc
    · intro j hj hne
      by_cases hjb : (b j).coeff m = 0
      · exact mul_eq_zero.mpr (Or.inl hjb)
      · have hlt : j < k :=
          lt_of_le_of_ne (s.le_max' j (Finset.mem_filter.mpr ⟨hj, hjb⟩)) hne
        apply mul_eq_zero.mpr
        right
        apply coeff_eq_zero_of_natDegree_lt
        rwa [falling_degree]
    · exact fun h => (h hk.1).elim

end YoungRuns
