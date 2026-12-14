import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Summable losses under a power-scale descent. -/

namespace CircuitDescent

open Real

theorem uniform_bound (F : ℕ → ℝ) (pos : ∀ n, 0 < F n)
    (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (step : ∀ n > N, ∃ t < n, 1 < t ∧ t^5 ≤ n^4 ∧
      F t * exp (-(C / log n)) ≤ F n) :
    ∃ c > (0 : ℝ), ∀ n, c ≤ F n := by
  let G : ℕ → ℝ := fun n => F n * exp (-(4*C / log n))
  obtain ⟨m, _, hmin⟩ := Finset.exists_min_image (Finset.range (N+1)) G
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  refine ⟨G m, mul_pos (pos m) (exp_pos _), fun n => ?_⟩
  have aux : G m ≤ G n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ N
      · exact hmin n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      obtain ⟨t, htn, ht, hpow, hF⟩ := step n (lt_of_not_ge hn)
      have ht' : (1 : ℝ) < t := by exact_mod_cast ht
      have hn' : (1 : ℝ) < n := by exact_mod_cast ht.trans htn
      have hp : (t : ℝ)^5 ≤ (n : ℝ)^4 := by exact_mod_cast hpow
      have hlog := log_le_log (by positivity : (0 : ℝ) < (t : ℝ)^5) hp
      rw [log_pow, log_pow] at hlog
      norm_num at hlog
      have hd : 5*C / log n ≤ 4*C / log t := by
        rw [div_le_div_iff₀ (log_pos hn') (log_pos ht')]
        nlinarith only [mul_le_mul_of_nonneg_left hlog hC]
      apply (ih t htn).trans
      change F t * exp _ ≤ F n * exp _
      apply le_trans _ (mul_le_mul_of_nonneg_right hF (exp_pos _).le)
      rw [mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (pos t).le
      rw [exp_le_exp]
      have he : 5*C / log n = C / log n + 4*C / log n := by
        rw [← add_div]
        congr 1
        ring
      linarith only [hd, he]
  apply aux.trans
  have h : exp (-(4*C / log n)) ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (by positivity) (log_natCast_nonneg n)))
  exact mul_le_of_le_one_right (pos n).le h

end CircuitDescent
