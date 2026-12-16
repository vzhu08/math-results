import AstraLive.YoungRuns1a.QuadrantGap
import AstraLive.YoungRuns1a.Flip

namespace YoungRuns1a
open scoped InnerProductSpace Classical
noncomputable section

theorem J_energy (u : Lattice) : energy (J u) = energy u := by
  unfold energy
  rw [← Equiv.sum_comp reverseLetter (fun i => ‖projectQ u - shift (step i) (projectQ u)‖^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [step_reverse, neg_difference, ← J_projectQ,
    ← J_norm (projectQ u - shift (step i).swap (projectQ u)), map_sub, J_shift, Prod.swap_swap]

private theorem boundary_edge (d x : Point) (u : Lattice)
    (h : (x + d = 0 ∧ ¬ Quadrant x) ∨ (x = 0 ∧ ¬ Quadrant (x+d))) :
    ‖u.val 0‖ ≤ ‖projectQ u - shift d (projectQ u)‖ := by
  refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) _ x)
  rw [lp.coeFn_sub, Pi.sub_apply, shift_apply, projectQ_apply, projectQ_apply]
  have hQ : Quadrant 0 := ⟨le_rfl, le_rfl⟩
  rcases h with ⟨he, hout⟩ | ⟨rfl, hout⟩
  · rw [he, ite_eq_left hQ, ite_eq_right hout, zero_sub, norm_neg]
  · rw [ite_eq_left hQ, ite_eq_right hout, sub_zero]

/-- Two different coordinate edges connect the origin to the zero extension. -/
theorem origin_energy (u : Lattice) : 2 * ‖u.val 0‖^2 ≤ energy u := by
  have hx := boundary_edge (step 0) (-1, 0) u (by left; unfold Quadrant; decide)
  have hy := boundary_edge (step 2) 0 u (by right; unfold Quadrant; decide)
  rw [energy, Fin.sum_univ_three]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
  linarith only [h₁, h₂, sq_nonneg ‖projectQ u - shift (step 1) (projectQ u)‖]

/-- Recover the source from the vector of first-coordinate tail sums. -/
def tailDifference (b : Lattice) := projectQ (b - shift (step 0) b)

theorem tailDifference_apply (b : Lattice) (x : Point) (hx : Quadrant x) :
    (tailDifference b).val x = b.val x - b.val (x + step 0) := by
  rw [tailDifference, projectQ_apply, ite_eq_left hx, lp.coeFn_sub, Pi.sub_apply, shift_apply]

theorem difference_energy (i : Fin 3) (u : Lattice) :
    ‖projectQ u - shift (step i) (projectQ u)‖ ≤ Real.sqrt (energy u) := by
  rw [← Real.sqrt_sq (norm_nonneg (projectQ u - shift (step i) (projectQ u)))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => ‖projectQ u - shift (step j) (projectQ u)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Summation by parts as an identity on the whole Hilbert space. -/
theorem tail_pairing (b u : Lattice) :
    ‖⟪tailDifference b, u⟫_ℂ‖ ≤ ‖b‖ * Real.sqrt (energy u) := by
  rw [tailDifference, projectQ_inner, inner_sub_left, shift_adjoint, ← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  rw [neg_difference]
  exact mul_le_mul_of_nonneg_left (difference_energy 0 u) (norm_nonneg _)

end
end YoungRuns1a
