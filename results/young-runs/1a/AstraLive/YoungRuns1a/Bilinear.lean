import AstraLive.YoungRuns1a.Transpose

namespace YoungRuns1a
open scoped InnerProductSpace ComplexConjugate Classical
noncomputable section

def bar (u : Lattice) : Lattice :=
  ⟨fun x => conj (u.val x), u.property.norm.mono fun _ => (Complex.norm_conj _).le⟩

theorem bar_apply (u : Lattice) (x : Point) : (bar u).val x = conj (u.val x) := rfl

@[simp] theorem bar_sub (u v : Lattice) : bar (u - v) = bar u - bar v := by
  apply lp.ext
  funext x
  exact map_sub (starRingEnd ℂ) _ _

@[simp] theorem bar_add (u v : Lattice) : bar (u + v) = bar u + bar v := by
  apply lp.ext
  funext x
  exact map_add (starRingEnd ℂ) _ _

@[simp] theorem bar_bar (u : Lattice) : bar (bar u) = u := by
  apply lp.ext
  funext x
  exact star_star _

@[simp] theorem bar_mass : bar mass = mass := by
  apply lp.ext
  funext x
  rw [bar_apply, mass, lp.single_apply, Pi.single_apply]
  split <;> simp

theorem bar_step (t : ℝ) (i : Fin 3) (u : Lattice) :
    bar (weightedStep t i u) = weightedStep t i (bar u) := by
  apply lp.ext
  funext x
  rw [bar_apply, weightedStep_apply, weightedStep_apply, bar_apply]
  split <;> simp

theorem bar_inverse {A : Operator} (ha : IsUnit A) (h : ∀ u, bar (A u) = A (bar u)) (u : Lattice) :
    bar (Ring.inverse A u) = Ring.inverse A (bar u) := by
  have he := h (Ring.inverse A u)
  rw [← mul_apply_eq_comp A, Ring.mul_inverse_cancel _ ha, one_apply_eq_self] at he
  rw [he, ← mul_apply_eq_comp (Ring.inverse A), Ring.inverse_mul_cancel _ ha, one_apply_eq_self]

theorem bar_weight {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (i : Fin 3) (u : Lattice) :
    bar (runWeight (weightedStep t i) u) = runWeight (weightedStep t i) (bar u) := by
  have h : ‖weightedStep t i‖ ≤ 1/2 := (norm_weightedStep _ _).trans
    (by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact hu)
  have hd (v : Lattice) :
      bar (runDen (weightedStep t i) v) = runDen (weightedStep t i) (bar v) := by
    simp only [runDen, add_apply, sub_apply, one_apply_eq_self, mul_apply_eq_comp, bar_add,
      bar_sub, bar_step]
  simp only [runWeight, mul_apply_eq_comp, bar_inverse (den_unit_closed h) hd, bar_step]

theorem bar_kernel {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (u : Lattice) :
    bar (L t u) = L t (bar u) := by
  simp only [L, walkKernel, Fin.sum_univ_three, add_apply, sub_apply, one_apply_eq_self,
    bar_add, bar_sub, bar_weight ht hu]

theorem bar_resolvent {t : ℝ} (ht : 0 ≤ t) (hu : t < 1/2) (u : Lattice) :
    bar (resolvent t u) = resolvent t (bar u) :=
  bar_inverse (L_unit (by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact hu))
    (bar_kernel ht hu.le) _

/-- Bilinear pairing with the coordinate interchange on the first input. -/
def test (u : Lattice) : Lattice →L[ℂ] ℂ := innerSL ℂ (J (bar u))

theorem test_apply (u v : Lattice) : test u v = ⟪J (bar u), v⟫_ℂ := rfl

theorem test_mass (u : Lattice) : test mass u = u.val 0 := by
  rw [test_apply, bar_mass, J_inner, mass, lp.inner_single_left]
  simp [J_apply]

theorem test_symmetric (u v : Lattice) : test u v = test v u := by
  rw [test_apply, test_apply, J_inner (bar u) v, lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  rw [J_apply, J_apply, bar_apply, bar_apply]
  simp [RCLike.inner_apply, mul_comm]

theorem test_resolvent {t : ℝ} (ht : 0 ≤ t) (hu : t < 1/2) (u v : Lattice) :
    test u (resolvent t v) = test v (resolvent t u) := by
  rw [test_symmetric, test_apply, bar_resolvent ht hu, paired_resolvent ht hu]
  rfl

theorem norm_bar (u : Lattice) : ‖bar u‖ = ‖u‖ := by
  apply le_antisymm <;> apply lp.norm_mono (by norm_num) <;> intro x <;>
    rw [bar_apply, Complex.norm_conj]

end
end YoungRuns1a
