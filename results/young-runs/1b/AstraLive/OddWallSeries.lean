import AstraLive.OddCompression
import AstraLive.OddRunSymbol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/- The generating denominator and the truncation method follow
the G wall calculation. H has signed Fibonacci coefficients. -/
namespace YoungRuns
open Filter Topology
noncomputable section

def jumpCoeff : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => jumpCoeff n - jumpCoeff (n+1)

theorem jumpCoeff_step (k : ℕ) :
    jumpCoeff (k+2) = jumpCoeff k - jumpCoeff (k+1) := by rw [jumpCoeff]

variable {R : Type*} [NormedRing R] [NormOneClass R]

theorem norm_jumpCoeff (n : ℕ) : ‖(jumpCoeff n : R)‖ ≤ (5/3 : ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => norm_num [jumpCoeff]
    | k+2 =>
      rw [jumpCoeff_step, Int.cast_sub]
      apply (norm_sub_le _ _).trans
      apply (add_le_add (ih k (by omega)) (ih (k+1) (by omega))).trans
      rw [pow_succ _ (k+1), pow_succ _ k]
      linarith [show 0 ≤ (5/3 : ℝ)^k by positivity]

def jumpTerm (T : R) (n : ℕ) := T^(n+1) * (jumpCoeff (n+1) : R)

omit [NormOneClass R] in
theorem jump_partial (T : R) (k : ℕ) :
    oddRunDen T * (∑ n ∈ Finset.range k, jumpTerm T n) =
      T - (jumpTerm T k + T * T^(k+1) * (jumpCoeff k : R)) := by
  induction k with
  | zero => simp [jumpTerm, jumpCoeff]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    unfold oddRunDen jumpTerm
    rw [jumpCoeff_step k, Int.cast_sub, pow_succ' T (k+1)]
    simp only [add_mul, sub_mul, mul_sub, one_mul, mul_assoc]
    abel

theorem jump_bound {T : R} (h : ‖T‖ ≤ 1/2) (n : ℕ) :
    ‖jumpTerm T n‖ ≤ (5/6 : ℝ)^(n+1) := by
  apply (norm_mul_le _ _).trans
  have hp := (norm_pow_le T (n+1)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
  refine (mul_le_mul hp (norm_jumpCoeff _) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_pow, show (1/2 : ℝ) * (5/3) = 5/6 by norm_num]

variable [CompleteSpace R]

theorem jump_summable {T : R} (h : ‖T‖ ≤ 1/2) : Summable (jumpTerm T) := by
  refine ((summable_geometric_of_lt_one (r := (5/6 : ℝ)) (by norm_num)
    (by norm_num)).mul_right (5/6)).of_norm_bounded ?_
  intro n
  rw [← pow_succ]
  exact jump_bound h n

theorem jump_sum {T : R} (h : ‖T‖ ≤ 1/2) : HasSum (jumpTerm T) (oddRunWeight T) := by
  have hs := (jump_summable h).hasSum
  have hz : Tendsto (fun k : ℕ => T * T^(k+1) * (jumpCoeff k : R)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun k : ℕ => (5/6 : ℝ)^k)
    · intro k
      rw [← pow_succ']
      apply (norm_mul_le _ _).trans
      have hp : ‖T^(k+1+1)‖ ≤ (1/2 : ℝ)^k :=
        (norm_pow_le T _).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
      refine (mul_le_mul hp (norm_jumpCoeff _) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [← mul_pow, show (1/2 : ℝ) * (5/3) = 5/6 by norm_num]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr := tendsto_const_nhds (x := T) |>.sub ((jump_summable h).tendsto_atTop_zero.add hz)
  have hl := hs.tendsto_sum_nat.const_mul (oddRunDen T)
  have he := tendsto_nhds_unique hl (hr.congr (fun k => (jump_partial T k).symm))
  rw [add_zero, sub_zero] at he
  unfold oddRunWeight
  have hh := congrArg (fun y => Ring.inverse (oddRunDen T) * y) he
  rw [← mul_assoc, Ring.inverse_mul_cancel _ (den_unit_closed h), one_mul] at hh
  rw [← hh]
  exact hs

def wallDefect (z : ℂ) (k : ℕ) : ℂ :=
  z^(k+1) * ((jumpCoeff (k+1) : ℂ) + z * jumpCoeff k) / oddRunDen z

theorem truncated_wave {z : ℂ} (hz : oddRunDen z ≠ 0) (k : ℕ) :
    (∑ n ∈ Finset.range k, jumpTerm z n) = oddSymbol z - wallDefect z k := by
  rw [oddSymbol, show oddDenominator z = oddRunDen z by rfl, wallDefect, ← sub_div]
  apply (eq_div_iff hz).mpr
  rw [mul_comm, jump_partial, jumpTerm]
  ring

theorem full_wave {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    HasSum (jumpTerm z) (oddSymbol z) := by
  have he : oddRunWeight z = oddSymbol z := by
    rw [oddRunWeight, oddSymbol, Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]
    rfl
  rw [← he]
  exact jump_sum hz

end
end YoungRuns
