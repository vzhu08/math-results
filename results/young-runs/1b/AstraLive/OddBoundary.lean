import AstraLive.OddQuadrantGap
import AstraLive.OddTranspose

/- Tail-pairing estimates adapted from 1a to the bilinear flip. -/
namespace YoungRuns
open scoped InnerProductSpace Classical ComplexConjugate
noncomputable section

theorem barSwap_apply (u : Lattice) (x : LatticePoint) :
    (barSwap u).val x = conj (u.val x.swap) := rfl

@[simp] theorem barSwap_norm (u : Lattice) : ‖barSwap u‖ = ‖u‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) lattice_two_pos.ne').mp
  rw [lp.norm_rpow_eq_tsum lattice_two_pos, lp.norm_rpow_eq_tsum lattice_two_pos,
    ← (Equiv.prodComm ℤ ℤ).tsum_eq (fun x => ‖u.val x‖ ^ (2 : ENNReal).toReal)]
  apply tsum_congr
  intro x
  rw [barSwap_apply, Complex.norm_conj]
  rfl

theorem barSwap_sub (u v : Lattice) : barSwap (u - v) = barSwap u - barSwap v := by
  apply lp.ext
  funext x
  simp only [barSwap_apply, lp.coeFn_sub, Pi.sub_apply, map_sub]

theorem barSwap_projectQ (u : Lattice) : barSwap (projectQ u) = projectQ (barSwap u) := by
  apply lp.ext
  funext x
  rw [barSwap_apply, projectQ_apply, projectQ_apply, barSwap_apply]
  have he : Quadrant x.swap ↔ Quadrant x := and_comm
  rw [he]
  split <;> simp

theorem barSwap_shift (d : LatticePoint) (u : Lattice) :
    barSwap (shift d u) = shift d.swap (barSwap u) := rfl

theorem shift_left_neg (d : LatticePoint) (u : Lattice) : shift (-d) (shift d u) = u := by
  apply lp.ext
  funext x
  rw [shift_apply, shift_apply, neg_add_cancel_right]

theorem shift_adjoint (d : LatticePoint) (u v : Lattice) : ⟪shift d u, v⟫_ℂ = ⟪u, shift (-d) v⟫_ℂ := by
  rw [← shift_inner (-d), shift_left_neg]

theorem neg_difference (d : LatticePoint) (u : Lattice) :
    ‖u - shift (-d) u‖ = ‖u - shift d u‖ := by
  rw [← shift_norm (-d) (u - shift d u), map_sub, shift_left_neg, norm_sub_rev]

theorem barSwap_energy (u : Lattice) : energy (barSwap u) = energy u := by
  unfold energy
  rw [← Equiv.sum_comp reverseRow (fun i => ‖projectQ u - shift (direction i) (projectQ u)‖^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [direction_reverse, neg_difference, ← barSwap_projectQ,
    ← barSwap_norm (projectQ u - shift (direction i).swap (projectQ u)), barSwap_sub, barSwap_shift, Prod.swap_swap]

private theorem boundary_edge (d x : LatticePoint) (u : Lattice)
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
  have hx := boundary_edge (direction 0) (-1, 0) u (by left; unfold Quadrant; decide)
  have hy := boundary_edge (direction 2) 0 u (by right; unfold Quadrant; decide)
  rw [energy, Fin.sum_univ_three]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
  linarith only [h₁, h₂, sq_nonneg ‖projectQ u - shift (direction 1) (projectQ u)‖]

/-- Recover the source from the vector of first-coordinate tail sums. -/
def tailDifference (b : Lattice) := projectQ (b - shift (direction 0) b)

theorem tailDifference_apply (b : Lattice) (x : LatticePoint) (hx : Quadrant x) :
    (tailDifference b).val x = b.val x - b.val (x + direction 0) := by
  rw [tailDifference, projectQ_apply, ite_eq_left hx, lp.coeFn_sub, Pi.sub_apply, shift_apply]

theorem difference_energy (i : Fin 3) (u : Lattice) :
    ‖projectQ u - shift (direction i) (projectQ u)‖ ≤ Real.sqrt (energy u) := by
  rw [← Real.sqrt_sq (norm_nonneg (projectQ u - shift (direction i) (projectQ u)))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => ‖projectQ u - shift (direction j) (projectQ u)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Summation by parts as an identity on the whole Hilbert space. -/
theorem tail_pairing (b u : Lattice) :
    ‖⟪tailDifference b, u⟫_ℂ‖ ≤ ‖b‖ * Real.sqrt (energy u) := by
  rw [tailDifference, projectQ_inner, inner_sub_left, shift_adjoint, ← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  rw [neg_difference]
  exact mul_le_mul_of_nonneg_left (difference_energy 0 u) (norm_nonneg _)

end
end YoungRuns
