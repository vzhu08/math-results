import AstraLive.YoungRuns1a.Compression
import AstraLive.YoungRuns1a.KernelDefinition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

namespace YoungRuns1a
open Filter Topology
noncomputable section

/-- For n ≥ 1 the coefficient of z^n in z²/(1-z+z²).
The extra initial term makes the recurrence homogeneous at n = 0. -/
def cycleCoeff : ℕ → ℤ
  | 0 => -1
  | 1 => 0
  | n+2 => cycleCoeff (n+1) - cycleCoeff n

theorem cycle_step (k : ℕ) : cycleCoeff (k+2) = cycleCoeff (k+1) - cycleCoeff k := by
  rw [cycleCoeff]

theorem cycle_neg (n : ℕ) : cycleCoeff (n+3) = - cycleCoeff n := by
  rw [cycle_step (n+1), cycle_step n]
  abel

theorem cycle_cases (n : ℕ) :
    cycleCoeff n = -1 ∨ cycleCoeff n = 0 ∨ cycleCoeff n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | k+3 =>
      rw [cycle_neg]
      rcases ih k (by omega) with h | h | h <;> simp [h]

variable {R : Type*} [NormedRing R] [NormOneClass R]

theorem norm_cycle (n : ℕ) : ‖(cycleCoeff n : R)‖ ≤ 1 := by
  rcases cycle_cases n with h | h | h <;> simp [h]

def jumpTerm (T : R) (n : ℕ) := T^(n+1) * (cycleCoeff (n+1) : R)

omit [NormOneClass R] in
theorem jump_partial (T : R) (k : ℕ) :
    runDen T * (∑ n ∈ Finset.range k, jumpTerm T n) =
      T*T - (jumpTerm T k - T * T^(k+1) * (cycleCoeff k : R)) := by
  induction k with
  | zero => simp [jumpTerm, cycleCoeff]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    unfold runDen jumpTerm
    rw [cycle_step k, Int.cast_sub, pow_succ' T (k+1)]
    simp only [add_mul, sub_mul, mul_sub, one_mul, mul_assoc]
    abel

variable [CompleteSpace R]

theorem jump_summable {T : R} (h : ‖T‖ < 1) :
    Summable (jumpTerm T) := by
  refine ((summable_geometric_of_lt_one (norm_nonneg T) h).mul_right ‖T‖).of_norm_bounded ?_
  intro n
  rw [← pow_succ]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_cycle _)).trans (norm_pow_le T _))

theorem jump_sum {T : R} (h : ‖T‖ ≤ 1/2) : HasSum (jumpTerm T) (runWeight T) := by
  have ht : ‖T‖ < 1 := by linarith
  have hs := (jump_summable ht).hasSum
  have hz : Tendsto (fun k : ℕ => T * T^(k+1) * (cycleCoeff k : R)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun k : ℕ => ‖T‖^(k+2))
    · intro k
      rw [← pow_succ']
      exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_cycle _)).trans (norm_pow_le T _))
    · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).comp
        (tendsto_add_atTop_nat 2)
  have hr := tendsto_const_nhds (x := T*T) |>.sub
    ((jump_summable ht).tendsto_atTop_zero.sub hz)
  have hl := (hs.tendsto_sum_nat.const_mul (runDen T))
  have he := tendsto_nhds_unique hl (hr.congr (fun k => (jump_partial T k).symm))
  rw [sub_zero, sub_zero] at he
  unfold runWeight
  rw [← he, ← mul_assoc, Ring.inverse_mul_cancel _ (den_unit_closed h), one_mul]
  exact hs

def wallDefect (z : ℂ) (k : ℕ) : ℂ :=
  z^(k+1) * ((cycleCoeff (k+1) : ℂ) - z * cycleCoeff k) / runDen z

theorem truncated_wave {z : ℂ} (hz : runDen z ≠ 0) (k : ℕ) :
    (∑ n ∈ Finset.range k, jumpTerm z n) = runKernel z - wallDefect z k := by
  rw [runKernel, show 1-z+z^2 = runDen z by rw [runDen, sq], wallDefect, ← sub_div]
  apply (eq_div_iff hz).mpr
  rw [mul_comm, jump_partial, jumpTerm]
  ring

theorem full_wave {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    HasSum (jumpTerm z) (runKernel z) := by
  have he : runWeight z = runKernel z := by
    rw [runWeight, runKernel, Ring.inverse_eq_inv, runDen, sq, div_eq_mul_inv, mul_comm]
  rw [← he]
  exact jump_sum hz

end
end YoungRuns1a
