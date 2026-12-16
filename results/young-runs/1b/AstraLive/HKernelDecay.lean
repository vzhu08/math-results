import AstraLive.HFourierBase

/- Adapted from KernelDecay for Fibonacci jumps. -/
namespace YoungRuns1b
open YoungRuns1a
open scoped Classical
noncomputable section

private theorem summable_jump_bound (m : ℕ) :
    Summable (fun n : ℕ => (3*((n : ℝ)+1))^m * (5/6 : ℝ)^(n+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m
    (show ‖(5/6:ℝ)‖ < 1 by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one, mul_pow, mul_assoc] using
    ((summable_nat_add_iff 1).mpr h).mul_left ((3:ℝ)^m)

theorem weight_localized {t : ℂ} (ht : ‖t‖ ≤ 1/2) (i : Fin 3) :
    Localized (oddRunWeight (YoungRuns.weightedStep t i)) := by
  apply localized_of_decay
  intro m
  refine ⟨∑' n : ℕ, (3*((n : ℝ)+1))^m * (5/6 : ℝ)^(n+1), fun x d => ?_⟩
  have he := (run_entry ht (lp.single 2 (x+d) (1:ℂ)) x i).mul_left ((radius d : ℂ)^m)
  have hn : ‖(radius d : ℂ)^m‖ = radius d^m := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (radius_pos _).le]
  rw [← hn, ← norm_mul]
  apply he.norm_le_of_bounded (summable_jump_bound m).hasSum
  intro n
  change ‖(radius d : ℂ)^m * (jumpTerm t n *
    entry (translate (displacement i (n+1))) x (x+d))‖ ≤ _
  rw [translate_entry]
  split
  · rename_i h
    rw [mul_one, norm_mul, hn, ← h.2.2]
    have hb := jump_bound ht n
    exact mul_le_mul (pow_le_pow_left₀ (radius_pos _).le (radius_displacement _ _) _)
      hb (norm_nonneg _) (by positivity)
  · rw [mul_zero, mul_zero, norm_zero]
    positivity

theorem L_localized {t : ℂ} (ht : ‖t‖ ≤ 1/2) : Localized (L t) := by
  rw [L, kernelH, oddWalkKernel, Fin.sum_univ_three, ← sub_sub, ← sub_sub]
  exact ((localized_identity.sub (weight_localized ht 0)).sub
    (weight_localized ht 1)).sub (weight_localized ht 2)

end
end YoungRuns1b
