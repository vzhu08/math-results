import AstraLive.YoungRuns1a.QuadrantGap
import AstraLive.YoungRuns1a.Flip

namespace YoungRuns1a
open scoped InnerProductSpace
noncomputable section

def Paired (A B : Operator) := ∀ u v, ⟪J (A u), v⟫_ℂ = ⟪J u, B v⟫_ℂ

theorem Paired.inverse {A B : Operator} (h : Paired A B) (ha : IsUnit A) (hb : IsUnit B) :
    Paired (Ring.inverse A) (Ring.inverse B) := by
  intro u v
  have he := h (Ring.inverse A u) (Ring.inverse B v)
  rw [← mul_apply_eq_comp A, Ring.mul_inverse_cancel _ ha, one_apply_eq_self,
    ← mul_apply_eq_comp B, Ring.mul_inverse_cancel _ hb, one_apply_eq_self] at he
  exact he.symm

theorem Paired.runWeight {A B : Operator} (h : Paired A B) (ha : ‖A‖ ≤ 1/2) (hb : ‖B‖ ≤ 1/2) :
    Paired (YoungRuns1a.runWeight A) (YoungRuns1a.runWeight B) := by
  have hd : Paired (runDen A) (runDen B) := by
    intro u v
    simp only [runDen, add_apply, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, h _ _]
  intro u v
  obtain ⟨x, rfl⟩ : ∃ x, u = runDen A x := by
    refine ⟨Ring.inverse (runDen A) u, ?_⟩
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (den_unit_closed ha), one_apply_eq_self]
  rw [← mul_apply_eq_comp (YoungRuns1a.runWeight A), runWeight_mul_den ha,
    mul_apply_eq_comp, h, h, hd,
    ← mul_apply_eq_comp (runDen B)]
  rw [YoungRuns1a.runWeight, ← mul_assoc, Ring.mul_inverse_cancel _ (den_unit_closed hb),
    one_mul, mul_apply_eq_comp]

theorem paired_step (t : ℝ) (i : Fin 3) :
    Paired (weightedStep t i) (weightedStep t (reverseLetter i)) := by
  intro u v
  rw [weightedStep, weightedStep, smul_apply, smul_apply, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, J_translate]

theorem paired_L {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) : Paired (L t) (L t) := by
  intro u v
  have h (i : Fin 3) : ‖weightedStep t i‖ ≤ 1/2 :=
    (norm_weightedStep _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact ht')
  rw [L, walkKernel, sub_apply, sub_apply, one_apply_eq_self, one_apply_eq_self, map_sub,
    inner_sub_left, inner_sub_right, sum_apply, sum_apply, map_sum, sum_inner, inner_sum]
  congr 1
  rw [← Equiv.sum_comp reverseLetter (fun i => ⟪J u, runWeight (weightedStep t i) v⟫_ℂ)]
  exact Finset.sum_congr rfl fun i _ => (paired_step t i).runWeight (h _) (h _) u v

/-- Hermitian version of the transpose symmetry on the real radial line. -/
theorem paired_resolvent {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/2) (u v : Lattice) :
    ⟪J (resolvent t u), v⟫_ℂ = ⟪J u, resolvent t v⟫_ℂ := by
  have h := L_unit (t := (t : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact ht')
  exact (paired_L ht ht'.le).inverse h h u v

end
end YoungRuns1a
