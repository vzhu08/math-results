import AstraLive.YoungRuns1a.Moments
import AstraLive.YoungRuns1a.PointKernel

namespace YoungRuns1a
open scoped Classical
noncomputable section

theorem radius_displacement (r : Fin 3) (n : ℕ) :
    radius (displacement r (n+1)) ≤ 3*((n : ℝ)+1) := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
  have h₁ : ‖(n : ℤ)+1‖ ≤ (n : ℝ)+1 := by
    simpa using norm_add_le (n : ℤ) 1
  have h₂ : ‖(-1 : ℤ) + -(n : ℤ)‖ ≤ (n : ℝ)+1 := by
    rwa [show (-1 : ℤ) + -(n : ℤ) = -((n:ℤ)+1) by abel, norm_neg]
  rcases h with rfl | rfl | rfl <;>
    simp [radius, displacement, step] <;> linarith

theorem translate_entry (x y d : Point) :
    entry (translate d) x (x+y) = if Quadrant x ∧ Quadrant (x+d) ∧ d = y then 1 else 0 := by
  rw [entry, translate_apply, lp.single_apply, Pi.single_apply]
  simp only [add_right_inj, ite_and]

private theorem summable_jump_bound (m : ℕ) :
    Summable (fun n : ℕ => (3*((n : ℝ)+1))^m * (1/2 : ℝ)^(n+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one, mul_pow, mul_assoc] using
    ((summable_nat_add_iff 1).mpr h).mul_left ((3:ℝ)^m)

theorem weight_localized {t : ℂ} (ht : ‖t‖ ≤ 1/2) (i : Fin 3) :
    Localized (runWeight (weightedStep t i)) := by
  apply localized_of_decay
  intro m
  refine ⟨∑' n : ℕ, (3*((n : ℝ)+1))^m * (1/2 : ℝ)^(n+1), fun x d => ?_⟩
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
    have hb : ‖jumpTerm t n‖ ≤ (1/2:ℝ)^(n+1) := by
      rw [jumpTerm, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (norm_cycle _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) ht _)
    exact mul_le_mul (pow_le_pow_left₀ (radius_pos _).le (radius_displacement _ _) _)
      hb (norm_nonneg _) (by positivity)
  · rw [mul_zero, mul_zero, norm_zero]
    positivity

theorem Localized.sub {A B : Operator} (ha : Localized A) (hb : Localized B) :
    Localized (A-B) := by
  intro n
  obtain ⟨f,hf,fa⟩ := ha n
  obtain ⟨g,hg,gb⟩ := hb n
  refine ⟨_, hf.add hg, fun x d => ?_⟩
  have he : entry (A-B) x (x+d) = entry A x (x+d) - entry B x (x+d) := rfl
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (radius_pos d).le n)).trans ?_
  rw [mul_add]
  exact add_le_add (fa x d) (gb x d)

theorem localized_identity : Localized (1 : Operator) := by
  apply localized_of_decay
  intro n
  refine ⟨1, fun x d => ?_⟩
  rw [entry, one_apply_eq_self, lp.single_apply, Pi.single_apply]
  split
  · rename_i h
    have hd : d = 0 := by exact add_left_cancel (h.symm.trans (add_zero x).symm)
    simp [hd, radius]
  · simp

theorem L_localized {t : ℂ} (ht : ‖t‖ ≤ 1/2) : Localized (L t) := by
  rw [L, walkKernel, Fin.sum_univ_three, ← sub_sub, ← sub_sub]
  exact ((localized_identity.sub (weight_localized ht 0)).sub
    (weight_localized ht 1)).sub (weight_localized ht 2)

end
end YoungRuns1a
