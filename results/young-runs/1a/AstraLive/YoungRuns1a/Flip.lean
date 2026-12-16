import AstraLive.YoungRuns1a.Bilateral

namespace YoungRuns1a
open scoped InnerProductSpace
noncomputable section

def J : Operator := (reindex (Equiv.prodComm ℤ ℤ)).toContinuousLinearMap

theorem J_apply (u : Lattice) (x : Point) : (J u).val x = u.val x.swap := rfl

@[simp] theorem J_norm (u : Lattice) : ‖J u‖ = ‖u‖ := (reindex _).norm_map u

@[simp] theorem J_J (u : Lattice) : J (J u) = u := rfl

theorem J_inner (u v : Lattice) : ⟪J u, v⟫_ℂ = ⟪u, J v⟫_ℂ :=
  (reindex (Equiv.prodComm ℤ ℤ)).inner_map_map u (J v)

theorem J_projectQ (u : Lattice) : J (projectQ u) = projectQ (J u) := by
  apply lp.ext
  funext x
  rw [J_apply, projectQ_apply, projectQ_apply, J_apply]
  have he : Quadrant x.swap ↔ Quadrant x := and_comm
  by_cases hx : Quadrant x
  · rw [ite_eq_left (he.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (mt he.mp hx), ite_eq_right hx]

theorem J_shift (d : Point) (u : Lattice) : J (shift d u) = shift d.swap (J u) := rfl

theorem shift_left_neg (d : Point) (u : Lattice) : shift (-d) (shift d u) = u := by
  apply lp.ext
  funext x
  rw [shift_apply, shift_apply, neg_add_cancel_right]

theorem shift_adjoint (d : Point) (u v : Lattice) : ⟪shift d u, v⟫_ℂ = ⟪u, shift (-d) v⟫_ℂ := by
  rw [← shift_inner (-d), shift_left_neg]

theorem neg_difference (d : Point) (u : Lattice) :
    ‖u - shift (-d) u‖ = ‖u - shift d u‖ := by
  rw [← shift_norm (-d) (u - shift d u), map_sub, shift_left_neg, norm_sub_rev]

theorem translate_full (d : Point) (u : Lattice) :
    translate d u = projectQ (shift d (projectQ u)) := by
  apply lp.ext
  funext x
  rw [translate_apply, projectQ_apply, shift_apply, projectQ_apply, ite_and]

def reverseLetter : Equiv.Perm (Fin 3) := Equiv.swap 0 2

theorem step_reverse (i : Fin 3) : step (reverseLetter i) = -(step i).swap := by
  revert i
  decide

theorem J_translate (i : Fin 3) (u v : Lattice) :
    ⟪J (translate (step i) u), v⟫_ℂ = ⟪J u, translate (step (reverseLetter i)) v⟫_ℂ := by
  rw [translate_full, translate_full, J_projectQ, projectQ_inner, J_shift, shift_adjoint,
    J_projectQ, projectQ_inner, step_reverse]

end
end YoungRuns1a
