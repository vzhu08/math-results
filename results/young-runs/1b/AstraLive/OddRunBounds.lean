import AstraLive.OddGradedWalk
import AstraLive.OddRunSymbol
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace YoungRuns
noncomputable section

def oddGrowth : ℝ := 1 + Real.sqrt 2

theorem criticalH_positive : 0 < criticalH := by
  unfold criticalH
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

theorem oddGrowth_pos : 0 < oddGrowth := by unfold oddGrowth; positivity

theorem oddGrowth_square : oddGrowth * oddGrowth = 2 * oddGrowth + 1 := by
  unfold oddGrowth
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem oddGrowth_critical : oddGrowth * criticalH = 1 := by
  unfold oddGrowth criticalH
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem oddGrowth_lt_one {r : ℝ} (hr : r < criticalH) : oddGrowth * r < 1 :=
  (mul_lt_mul_of_pos_left hr oddGrowth_pos).trans_eq oddGrowth_critical

theorem odd_gap {r : ℝ} (hr : 0 ≤ r) (hr' : r < criticalH) :
    0 < 1 - 2*r - r*r := by
  have hs := mul_pos (sub_pos.mpr hr') (show 0 < Real.sqrt 2 + (1+r) by positivity)
  unfold criticalH at hs
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

variable {R : Type*} [NormedRing R] {S : Row → R} {r : ℝ}

theorem odd_other_bound (A : Row → R) (i : Row) (B : ℝ) (h : ∀ j, ‖A j‖ ≤ B) :
    ‖(∑ j, A j) - A i‖ ≤ 2 * B := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B (fun j _ => h j)).trans ?_)
  simp [Finset.card_erase_of_mem]

/-- The two different next directions cost one step. The same direction
must extend by two. The bound uses the positive root of B² = 2B + 1. -/
theorem norm_oddStarts (hr : 0 ≤ r) (hS : ∀ i, ‖S i‖ ≤ r) (i : Row) (m : ℕ) :
    ‖oddStarts S i m‖ ≤ (oddGrowth * r)^m := by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      rw [oddStarts_one, pow_one]
      exact (hS i).trans (le_mul_of_one_le_left hr (by unfold oddGrowth; simp))
    | n+2 =>
      have hu : ‖oddPaths S (n+1) - oddStarts S i (n+1)‖ ≤ 2 * (oddGrowth*r)^(n+1) := by
        rw [oddPaths_succ]
        exact odd_other_bound (fun j => oddStarts S j (n+1)) i _ (fun j => ih (n+1) (by omega) j)
      rw [oddStarts_step]
      have hs := (norm_mul_le (S i) (S i)).trans
        (mul_le_mul (hS i) (hS i) (norm_nonneg _) hr)
      have h₁ := (norm_mul_le (S i) (oddPaths S (n+1) - oddStarts S i (n+1))).trans
        (mul_le_mul (hS i) hu (norm_nonneg _) hr)
      have h₂ := (norm_mul_le (S i * S i) (oddStarts S i n)).trans
        (mul_le_mul hs (ih n (by omega) i) (norm_nonneg _) (mul_nonneg hr hr))
      refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      apply le_of_eq
      simp only [pow_succ]
      calc
        _ = (2*oddGrowth + 1) * (r*r) * (oddGrowth*r)^n := by ring
        _ = _ := by rw [← oddGrowth_square]; ring

variable [NormOneClass R]

theorem norm_oddPaths (hr : 0 ≤ r) (hS : ∀ i, ‖S i‖ ≤ r) (m : ℕ) :
    ‖oddPaths S m‖ ≤ 3 * (oddGrowth*r)^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [oddPaths_succ]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((oddGrowth*r)^(m+1))
      (fun i _ => norm_oddStarts hr hS i _)).trans ?_)
    simp

variable [CompleteSpace R]

omit [NormOneClass R] in
theorem summable_oddStarts (hr : 0 ≤ r) (hr' : r < criticalH) (hS : ∀ i, ‖S i‖ ≤ r)
    (i : Row) : Summable (oddStarts S i) :=
  (summable_geometric_of_lt_one (mul_nonneg oddGrowth_pos.le hr) (oddGrowth_lt_one hr')).of_norm_bounded
    (norm_oddStarts hr hS i)

theorem summable_oddPaths (hr : 0 ≤ r) (hr' : r < criticalH) (hS : ∀ i, ‖S i‖ ≤ r) :
    Summable (oddPaths S) :=
  ((summable_geometric_of_lt_one (mul_nonneg oddGrowth_pos.le hr)
    (oddGrowth_lt_one hr')).mul_left 3).of_norm_bounded (norm_oddPaths hr hS)

end
end YoungRuns
