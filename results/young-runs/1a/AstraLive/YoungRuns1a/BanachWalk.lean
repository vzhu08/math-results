import AstraLive.YoungRuns1a.WalkBounds
import AstraLive.YoungRuns1a.Transfer
import AstraLive.YoungRuns1a.WalkKernel

namespace YoungRuns1a
noncomputable section

variable {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    {S : Fin 3 → R} {r : ℝ}

omit [NormOneClass R] in
theorem runDen_unit {T : R} (h : ‖T‖ < 1 / 2) : IsUnit (runDen T) := by
  have ht : ‖T - T * T‖ < 1 := by
    refine (norm_sub_le _ _).trans_lt ?_
    nlinarith [norm_mul_le T T, norm_nonneg T]
  exact ⟨Units.oneSub _ ht, by change 1 - (T - T * T) = _; rw [sub_sub_eq_add_sub, add_sub_right_comm]; rfl⟩

theorem sum_paths_split (hr : 0 ≤ r) (hr' : r < 1 / 2) (hS : ∀ i, ‖S i‖ ≤ r) :
    (∑' n, paths S n) = 1 + ∑ i, ∑' n, starts S i n := by
  have h := (hasSum_nat_add_iff' (f := paths S) 1).mpr (summable_paths hr hr' hS).hasSum
  have ha (i : Fin 3) : HasSum (fun n => starts S i (n + 1)) (∑' n, starts S i n) := by
    simpa using (hasSum_nat_add_iff' (f := starts S i) 1).mpr (summable_starts hr hr' hS i).hasSum
  have hall := hasSum_sum (s := Finset.univ) (fun i _ => ha i)
  have heq := h.unique (hall.congr_fun (paths_succ S))
  simp only [Finset.sum_range_one, paths_zero] at heq
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

theorem sum_starts_step (hr : 0 ≤ r) (hr' : r < 1 / 2) (hS : ∀ i, ‖S i‖ ≤ r)
    (i : Fin 3) :
    (1 - S i) * (∑' n, starts S i n) =
      S i * S i * ((∑' n, paths S n) - ∑' n, starts S i n) := by
  have ha := (summable_starts hr hr' hS i).hasSum
  have h₁ : HasSum (fun n => starts S i (n+1)) (∑' n, starts S i n) := by
    simpa using (hasSum_nat_add_iff' 1).mpr ha
  have h₂ : HasSum (fun n => starts S i (n+2)) (∑' n, starts S i n) := by
    simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr ha
  have h := (h₁.mul_left (S i)).add
    (((summable_paths hr hr' hS).hasSum.sub ha).mul_left (S i * S i))
  rw [sub_mul, one_mul, sub_eq_iff_eq_add']
  exact h₂.unique (h.congr_fun (starts_step S i))

theorem kernel_mul_sum_paths (hr : 0 ≤ r) (hr' : r < 1 / 2) (hS : ∀ i, ‖S i‖ ≤ r) :
    walkKernel S * (∑' n, paths S n) = 1 := by
  let F (i : Fin 3) := Ring.inverse (1 - S i) * (S i * S i)
  have hu (i : Fin 3) : IsUnit (1 - S i) :=
    ⟨Units.oneSub (S i) ((hS i).trans_lt (by linarith)), rfl⟩
  refine eliminate_run_weights (fun i => ∑' n, starts S i n) F S
    (fun i => Ring.inverse (runDen (S i))) _ (sum_paths_split hr hr' hS) ?_ ?_ ?_
  · intro i
    dsimp [F]
    rw [mul_assoc, ← sum_starts_step hr hr' hS i, ← mul_assoc,
      Ring.inverse_mul_cancel _ (hu i), one_mul]
  · intro i
    dsimp [F]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hu i), one_mul]
  · intro i
    exact Ring.inverse_mul_cancel _ (runDen_unit ((hS i).trans_lt hr'))

omit [NormOneClass R] in
/-- A homogeneous solution would propagate through at most two alternative
directions at each change of run. Their combined weight is less than one. -/
theorem kernel_mul_zero (hr : 0 ≤ r) (hr' : r < 1 / 2) (hS : ∀ i, ‖S i‖ ≤ r)
    {X : R} (hX : walkKernel S * X = 0) : X = 0 := by
  let A (i : Fin 3) := runWeight (S i) * X
  have hsum : X = ∑ i, A i := by
    rw [walkKernel, sub_mul, one_mul, Finset.sum_mul, sub_eq_zero] at hX
    exact hX
  have he (i : Fin 3) : A i = S i * A i + S i * S i * (X - A i) := by
    have hd : runDen (S i) * A i = S i * S i * X := by
      unfold A runWeight
      rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (runDen_unit
        ((hS i).trans_lt hr')), one_mul]
    rw [runDen, add_mul, sub_mul, one_mul] at hd
    rw [mul_sub, ← hd, add_sub_cancel_right, add_sub_cancel]
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖A i‖)
    Finset.univ_nonempty
  have h₁ := (norm_mul_le (S i) (A i)).trans (mul_le_mul_of_nonneg_right (hS i) (norm_nonneg _))
  have hother : ‖X - A i‖ ≤ 2 * ‖A i‖ := by
    rw [hsum]
    exact norm_sum_others A i _ (fun j => hmax j (Finset.mem_univ j))
  have hs := (norm_mul_le (S i) (S i)).trans
    (mul_le_mul (hS i) (hS i) (norm_nonneg _) hr)
  have h₂ := (norm_mul_le (S i * S i) (X - A i)).trans
    (mul_le_mul hs hother (norm_nonneg _) (mul_nonneg hr hr))
  have hle : ‖A i‖ ≤ r * ‖A i‖ + r * r * (2 * ‖A i‖) :=
    (congrArg norm (he i)).le.trans ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  have hi : ‖A i‖ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg (A i)) (Ne.symm hne)
    have hgap : 0 < 1 - r - 2 * r * r := by nlinarith
    nlinarith only [hle, mul_pos hgap hpos]
  rw [hsum]
  exact Finset.sum_eq_zero fun j hj => norm_le_zero_iff.mp ((hmax j hj).trans_eq hi)

/-- The actual word sum converges to the two-sided rational inverse. -/
theorem analytic_walk_inverse (hr : 0 ≤ r) (hr' : r < 1 / 2) (hS : ∀ i, ‖S i‖ ≤ r) :
    IsUnit (walkKernel S) ∧ HasSum (paths S) (Ring.inverse (walkKernel S)) := by
  let U := ∑' n, paths S n
  have hleft : walkKernel S * U = 1 := kernel_mul_sum_paths hr hr' hS
  have hright : U * walkKernel S = 1 := by
    apply sub_eq_zero.mp
    apply kernel_mul_zero hr hr' hS
    rw [mul_sub, ← mul_assoc, hleft, one_mul, mul_one, sub_self]
  have hu : IsUnit (walkKernel S) := ⟨⟨_, U, hleft, hright⟩, rfl⟩
  have he : Ring.inverse (walkKernel S) = U := by
    calc
      _ = Ring.inverse (walkKernel S) * (walkKernel S * U) := by rw [hleft, mul_one]
      _ = U := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [he]
  exact ⟨hu, (summable_paths hr hr' hS).hasSum⟩

end
end YoungRuns1a
