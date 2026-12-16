import AstraLive.YoungRuns1a.GradedWalk
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

namespace YoungRuns1a

variable {R : Type*} [NormedRing R] [NormOneClass R] {S : Fin 3 → R} {r : ℝ}

omit [NormOneClass R] in
theorem norm_sum_others (A : Fin 3 → R) (i : Fin 3) (B : ℝ) (h : ∀ j, ‖A j‖ ≤ B) :
    ‖(∑ j, A j) - A i‖ ≤ 2 * B := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B (fun j _ => h j)).trans ?_)
  simp [Finset.card_erase_of_mem]

/-- Two choices at a switch and one at an extension give exponential base 2. -/
theorem norm_starts (hr : 0 ≤ r) (hS : ∀ i, ‖S i‖ ≤ r) (i : Fin 3) (m : ℕ) :
    ‖starts S i m‖ ≤ (2 * r)^m := by
  have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simpa using hb
    | n+2 =>
      have hu : ‖paths S n - starts S i n‖ ≤ 2 * (2 * r)^n := by
        cases n with
        | zero => simp
        | succ n =>
          rw [paths_succ]
          exact norm_sum_others (fun j => starts S j (n+1)) i _ (fun j => ih (n+1) (by omega) j)
      rw [starts_step]
      refine (norm_add_le _ _).trans ?_
      have hs := (norm_mul_le (S i) (S i)).trans
        (mul_le_mul (hS i) (hS i) (norm_nonneg _) hr)
      have h₁ := (norm_mul_le (S i) (starts S i (n+1))).trans
        (mul_le_mul (hS i) (ih (n+1) (by omega) i) (norm_nonneg _) hr)
      have h₂ := (norm_mul_le (S i * S i) (paths S n - starts S i n)).trans
        (mul_le_mul hs hu (norm_nonneg _) (mul_nonneg hr hr))
      refine (add_le_add h₁ h₂).trans ?_
      rw [pow_succ, pow_succ]
      exact le_of_eq (by ring)

theorem norm_paths (hr : 0 ≤ r) (hS : ∀ i, ‖S i‖ ≤ r) (m : ℕ) :
    ‖paths S m‖ ≤ 3 * (2 * r)^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [paths_succ]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((2 * r)^(m+1))
      (fun i _ => norm_starts hr hS i _)).trans ?_)
    simp

variable [CompleteSpace R]

theorem summable_starts (hr : 0 ≤ r) (hr' : r < 1 / 2) (hS : ∀ i, ‖S i‖ ≤ r)
    (i : Fin 3) : Summable (starts S i) :=
  (summable_geometric_of_lt_one (by linarith : 0 ≤ 2 * r) (by linarith)).of_norm_bounded
    (norm_starts hr hS i)

theorem summable_paths (hr : 0 ≤ r) (hr' : r < 1 / 2) (hS : ∀ i, ‖S i‖ ≤ r) :
    Summable (paths S) :=
  ((summable_geometric_of_lt_one (by linarith : 0 ≤ 2 * r) (by linarith)).mul_left 3).of_norm_bounded
    (norm_paths hr hS)

end YoungRuns1a
