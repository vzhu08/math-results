import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring
open Polynomial Matrix

namespace GraphPolynomial.Edge
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] {u v : V}

-- Interchanging the pinned rows accounts for the sign of the mixed term.
lemma mixed (D : Matrix V V R) (huv : u ≠ v) :
    ((D.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1)).det =
      -((D.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).det := by
  let B := (D.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)
  have he : (D.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1) =
      B.submatrix (Equiv.swap u v) id := by
    ext i j
    by_cases hi : i = u
    · subst i
      simp [B, updateRow_apply, huv]
    by_cases hj : i = v
    · subst i
      simp [B, updateRow_apply, huv]
    simp [B, updateRow_apply, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [he, det_permute, Equiv.Perm.sign_swap huv]
  simp [B]

lemma increment (D : Matrix V V R) (huv : u ≠ v) :
    ((D.updateRow u (D u + Pi.single v 1)).updateRow v (D v + Pi.single u 1)).det =
      D.det + D.adjugate v u + D.adjugate u v -
        ((D.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).det := by
  rw [det_updateRow_add, updateRow_comm D huv, updateRow_eq_self,
    det_updateRow_add, updateRow_eq_self, updateRow_comm D huv,
    det_updateRow_add, updateRow_comm D huv.symm, updateRow_eq_self,
    updateRow_comm D huv.symm, mixed D huv, adjugate_apply, adjugate_apply]
  ring

-- If two rows are diagonal, only permutations fixing their indices contribute.
lemma pinned (A B : Matrix V V R) (s : R)
    (hu : A u = Pi.single u s) (hu' : B u = Pi.single u s)
    (hv : A v = Pi.single v s) (hv' : B v = Pi.single v s)
    (hrest : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → A i j = B i j) : A.det = B.det := by
  rw [← det_transpose A, ← det_transpose B, det_apply', det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply]
  congr 1
  by_cases hσu : σ u = u
  · by_cases hσv : σ v = v
    · refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = u
      · subst i
        rw [hu, hu']
      by_cases hj : i = v
      · subst i
        rw [hv, hv']
      exact hrest i (σ i) hi hj
        (by simpa only [hσu] using σ.injective.ne hi)
        (by simpa only [hσv] using σ.injective.ne hj)
    · rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv, hσv]),
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv', hσv])]
  · rw [Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu, hσu]),
      Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu', hσu])]

lemma padded (B D : Matrix V V R) (huv : u ≠ v) (s : R)
    (hu : B u = Pi.single u s) (hv : B v = Pi.single v s)
    (hrest : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → B i j = D i j) :
    B.det = s ^ 2 * ((D.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).det := by
  let C := (D.updateRow u (s • Pi.single u 1)).updateRow v (s • Pi.single v 1)
  have he : B.det = C.det := by
    apply pinned B C s hu _ hv
    · ext j
      simp [C, Pi.single_apply, updateRow_apply]
    · intro i j hi hj hki hkj
      simpa only [C, updateRow_ne hj, updateRow_ne hi] using hrest i j hi hj hki hkj
    · ext j
      simp [C, Pi.single_apply, updateRow_apply, huv]
  rw [he]
  unfold C
  rw [det_updateRow_smul, updateRow_comm D huv, det_updateRow_smul,
    updateRow_comm D huv.symm, sq, mul_assoc]

end GraphPolynomial.Edge

open GraphPolynomial.Edge in
theorem GraphPolynomial.edgeCard :
    ∀ n : ℕ, 0 < n →
    let V := Fin n
    let M := Matrix V V ℤ
    let simple := fun A : M =>
      (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1)
    let edges := fun A : M =>
      (Finset.univ : Finset (V × V)).filter fun e => e.1 < e.2 ∧ A e.1 e.2 = 1
    let del := fun (A : M) (e : V × V) => Matrix.of fun i j =>
      if (i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1) then 0 else A i j
    let pin := fun (A : M) (e : V × V) => Matrix.of fun i j =>
      if i = e.1 ∨ j = e.1 ∨ i = e.2 ∨ j = e.2 then 0 else A i j
    let deck := fun (A : M) (f : M → V × V → M) =>
      (edges A).val.map fun e => Matrix.charpoly (f A e)
    ∀ A : M, simple A → ∀ e ∈ edges A,
      Polynomial.X ^ 2 * Matrix.charpoly (del A e) + Matrix.charpoly (pin A e) =
        Polynomial.X ^ 2 * (Matrix.charpoly A +
          (Matrix.adjugate A.charmatrix) e.2 e.1 + (Matrix.adjugate A.charmatrix) e.1 e.2) := by
  intro n _ V M simple edges del pin deck A ha e he
  obtain ⟨h, huv'⟩ : e.1 < e.2 ∧ A e.1 e.2 = 1 := (Finset.mem_filter.mp he).2
  have huv := h.ne
  have hvu' : A e.2 e.1 = 1 := (ha.2.1 e.2 e.1).trans huv'
  have hdel : (del A e).charmatrix =
      (A.charmatrix.updateRow e.1 (A.charmatrix e.1 + Pi.single e.2 1)).updateRow e.2
        (A.charmatrix e.2 + Pi.single e.1 1) := by
    ext i j
    by_cases hi : i = e.1
    · subst i
      by_cases hj : j = e.2
      · subst j
        simp [del, updateRow_apply, huv, huv']
      · simp [del, updateRow_apply, huv, hj, charmatrix_apply]
    by_cases hi' : i = e.2
    · subst i
      by_cases hj : j = e.1
      · subst j
        simp [del, updateRow_apply, hvu', charmatrix_apply]
      · simp [del, updateRow_apply, hi, hj, charmatrix_apply]
    simp [del, updateRow_apply, hi, hi', charmatrix_apply]
  have hpin : (pin A e).charmatrix.det = X ^ 2 *
      ((A.charmatrix.updateRow e.1 (Pi.single e.1 1)).updateRow e.2 (Pi.single e.2 1)).det := by
    apply padded _ _ huv X
    · funext j
      simp [pin, charmatrix_apply, diagonal_apply, Pi.single_apply, eq_comm]
    · funext j
      simp [pin, charmatrix_apply, diagonal_apply, Pi.single_apply, eq_comm]
    · intro i j hi hi' hj hj'
      simp [pin, charmatrix_apply, hi, hi', hj, hj']
  unfold Matrix.charpoly
  rw [hdel, increment _ huv, hpin]
  ring
