import AstraLive.OddRunBounds
import Mathlib.Analysis.Normed.Ring.Units

/-! The odd-run version of the Banach ring argument of 1a.
The denominator is 1 + T - T² and the contraction cost is 2r + r². -/

namespace YoungRuns
noncomputable section

variable {R : Type*}

def oddRunDen [Ring R] (T : R) := 1 + T - T * T
def oddRunWeight [Ring R] (T : R) := Ring.inverse (oddRunDen T) * T
def oddWalkKernel [Ring R] (S : Row → R) := 1 - ∑ i, oddRunWeight (S i)

variable [NormedRing R] [CompleteSpace R] {S : Row → R} {r : ℝ}

theorem oddRunDen_unit {T : R} (h : ‖T‖ < criticalH) : IsUnit (oddRunDen T) := by
  have ht : ‖T * T - T‖ < 1 := by
    refine (norm_sub_le _ _).trans_lt ?_
    linarith [norm_mul_le T T, norm_nonneg T, odd_gap (norm_nonneg T) h]
  refine ⟨Units.oneSub _ ht, ?_⟩
  change 1 - (T * T - T) = 1 + T - T * T
  rw [sub_sub_eq_add_sub]

theorem odd_kernel_injective (hr : 0 ≤ r) (hr' : r < criticalH) (hS : ∀ i, ‖S i‖ ≤ r)
    {Y : R} (hY : oddWalkKernel S * Y = 0) : Y = 0 := by
  let A (i : Row) := oddRunWeight (S i) * Y
  have hsum : Y = ∑ i, A i := by
    rw [oddWalkKernel, sub_mul, one_mul, Finset.sum_mul, sub_eq_zero] at hY
    exact hY
  have he (i : Row) : A i = S i * (Y - A i) + S i * S i * A i := by
    have hd : oddRunDen (S i) * A i = S i * Y := by
      unfold A oddRunWeight
      rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (oddRunDen_unit
        ((hS i).trans_lt hr')), one_mul]
    rw [oddRunDen, sub_mul, add_mul, one_mul] at hd
    rw [mul_sub, ← hd]
    abel
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖A i‖)
    Finset.univ_nonempty
  have hother : ‖Y - A i‖ ≤ 2 * ‖A i‖ := by
    rw [hsum]
    exact odd_other_bound A i _ (fun j => hmax j (Finset.mem_univ j))
  have hs := (norm_mul_le (S i) (S i)).trans
    (mul_le_mul (hS i) (hS i) (norm_nonneg _) hr)
  have h₁ := (norm_mul_le (S i) (Y - A i)).trans
    (mul_le_mul (hS i) hother (norm_nonneg _) hr)
  have h₂ := (norm_mul_le (S i * S i) (A i)).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hle := (congrArg norm (he i)).le.trans ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  have hi : ‖A i‖ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg (A i)) (Ne.symm hne)
    nlinarith only [hle, mul_pos (odd_gap hr hr') hpos]
  rw [hsum]
  exact Finset.sum_eq_zero fun j hj => norm_le_zero_iff.mp ((hmax j hj).trans_eq hi)

variable [NormOneClass R]

private theorem odd_paths_split (hr : 0 ≤ r) (hr' : r < criticalH) (hS : ∀ i, ‖S i‖ ≤ r) :
    (∑' n, oddPaths S n) = 1 + ∑ i, ∑' n, oddStarts S i n := by
  have h := (hasSum_nat_add_iff' (f := oddPaths S) 1).mpr (summable_oddPaths hr hr' hS).hasSum
  have ha (i : Row) : HasSum (fun n => oddStarts S i (n+1)) (∑' n, oddStarts S i n) := by
    simpa using (hasSum_nat_add_iff' (f := oddStarts S i) 1).mpr (summable_oddStarts hr hr' hS i).hasSum
  have hall := hasSum_sum (s := Finset.univ) (fun i _ => ha i)
  have heq := h.unique (hall.congr_fun (oddPaths_succ S))
  simp only [Finset.sum_range_one, oddPaths_zero] at heq
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

private theorem sum_first_odd (hr : 0 ≤ r) (hr' : r < criticalH) (hS : ∀ i, ‖S i‖ ≤ r)
    (i : Row) :
    oddRunDen (S i) * (∑' n, oddStarts S i n) = S i * (∑' n, oddPaths S n) := by
  let U := ∑' n, oddPaths S n
  let A := ∑' n, oddStarts S i n
  have ha := (summable_oddStarts hr hr' hS i).hasSum
  have h₁ : HasSum (fun n => oddStarts S i (n+1)) A := by
    simpa [A] using (hasSum_nat_add_iff' 1).mpr ha
  have h₂ : HasSum (fun n => oddStarts S i (n+2)) (A - S i) := by
    simpa [A, Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr ha
  have hu : HasSum (fun n => oddPaths S (n+1)) (U - 1) := by
    simpa [U] using (hasSum_nat_add_iff' 1).mpr (summable_oddPaths hr hr' hS).hasSum
  have h := ((hu.sub h₁).mul_left (S i)).add (ha.mul_left (S i * S i))
  have he : A - S i = S i * (U - 1 - A) + S i * S i * A :=
    h₂.unique (h.congr_fun (oddStarts_step S i))
  change oddRunDen (S i) * A = S i * U
  rw [oddRunDen, sub_mul, add_mul, one_mul]
  rw [mul_sub, mul_sub, mul_one] at he
  calc
    _ = (A - S i) + S i + S i * A - S i * S i * A := by abel
    _ = _ := by rw [he]; abel

/-- Convergence to a two-sided inverse on the entire subcritical disk. -/
theorem odd_analytic_walk_inverse (hr : 0 ≤ r) (hr' : r < criticalH) (hS : ∀ i, ‖S i‖ ≤ r) :
    IsUnit (oddWalkKernel S) ∧ HasSum (oddPaths S) (Ring.inverse (oddWalkKernel S)) := by
  let U := ∑' n, oddPaths S n
  have hleft : oddWalkKernel S * U = 1 := by
    have h (i : Row) : oddRunWeight (S i) * U = ∑' n, oddStarts S i n := by
      unfold U oddRunWeight
      rw [mul_assoc, ← sum_first_odd hr hr' hS, ← mul_assoc,
        Ring.inverse_mul_cancel _ (oddRunDen_unit ((hS i).trans_lt hr')), one_mul]
    rw [oddWalkKernel, sub_mul, one_mul, Finset.sum_mul]
    simp_rw [h]
    exact sub_eq_iff_eq_add.mpr (odd_paths_split hr hr' hS)
  have hright : U * oddWalkKernel S = 1 := by
    apply sub_eq_zero.mp
    apply odd_kernel_injective hr hr' hS
    rw [mul_sub, ← mul_assoc, hleft, one_mul, mul_one, sub_self]
  have hu : IsUnit (oddWalkKernel S) := ⟨⟨_, U, hleft, hright⟩, rfl⟩
  have he : Ring.inverse (oddWalkKernel S) = U := by
    calc
      _ = Ring.inverse (oddWalkKernel S) * (oddWalkKernel S * U) := by rw [hleft, mul_one]
      _ = U := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [he]
  exact ⟨hu, (summable_oddPaths hr hr' hS).hasSum⟩

end
end YoungRuns
