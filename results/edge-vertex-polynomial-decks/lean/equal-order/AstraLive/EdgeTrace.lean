import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Polynomial
namespace GraphPolynomial.TraceProof
variable {n : ℕ}

private lemma diffRow (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (∏ k ∈ Finset.univ.erase i, A.charmatrix k (σ k)) * derivative (A.charmatrix i (σ i)) =
      ∏ k, (A.charmatrix.updateRow i (Pi.single i 1)) k (σ k) := by
  rw [← Finset.prod_erase_mul _ (fun k => (A.charmatrix.updateRow i (Pi.single i 1)) k (σ k))
    (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    rw [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1]
  · rw [Matrix.updateRow_self, Pi.single_apply]
    by_cases h : σ i = i
    · rw [h, Matrix.charmatrix_apply_eq]
      simp
    · rw [Matrix.charmatrix_apply_ne _ _ _ (Ne.symm h)]
      simp [h]

private lemma jac (A : Matrix (Fin n) (Fin n) ℤ) :
    derivative A.charpoly = A.charmatrix.adjugate.trace := by
  rw [Matrix.charpoly, ← Matrix.det_transpose, Matrix.det_apply', map_sum]
  simp only [Matrix.transpose_apply, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.adjugate_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply, diffRow]

private lemma tr (A : Matrix (Fin n) (Fin n) ℤ) :
    ((A.map (C : ℤ →+* ℤ[X])) * A.charmatrix.adjugate).trace =
      X * derivative A.charpoly - (n : ℤ[X]) * A.charpoly := by
  have ha : A.map C = (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X]) - A.charmatrix := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.one_apply_ne h]
  rw [ha, sub_mul, smul_mul_assoc, one_mul, Matrix.mul_adjugate, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul, ← jac, Matrix.charpoly, mul_comm _ (n : ℤ[X])]

private lemma edge (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) ℤ[X])
    (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = A j i)
    (hb : ∀ i j, A i j = 0 ∨ A i j = 1) :
    (∑ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ A e.1 e.2 = 1),
      (B e.2 e.1 + B e.1 e.2)) = ((A.map (C : ℤ →+* ℤ[X])) * B).trace := by
  let F (i j : Fin n) := if i < j ∧ A i j = 1 then B j i else 0
  let G (i j : Fin n) := if i < j ∧ A i j = 1 then B i j else 0
  have hpoint (i j : Fin n) : C (A i j) * B j i = F i j + G j i := by
    rcases lt_trichotomy i j with hij | hij | hij
    · rcases hb i j with h | h <;> simp [F, G, hij, h, hij.not_gt]
    · subst j
      simp [F, G, hd]
    · rw [hs i j]
      rcases hb j i with h | h <;> simp [F, G, hij, h, hij.not_gt]
  have hpair (i j : Fin n) :
      (if i < j ∧ A i j = 1 then B j i + B i j else 0) = F i j + G i j := by
    unfold F G
    split <;> simp
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, hpoint,
    hpair, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

end GraphPolynomial.TraceProof

theorem GraphPolynomial.edgeTrace :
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
    ∀ A : M, simple A →
      (∑ e ∈ edges A, ((Matrix.adjugate A.charmatrix) e.2 e.1 +
        (Matrix.adjugate A.charmatrix) e.1 e.2)) =
      Polynomial.X * Polynomial.derivative (Matrix.charpoly A) - (n : Polynomial ℤ) * Matrix.charpoly A := by
  intro n _
  dsimp only
  intro A hA
  exact (GraphPolynomial.TraceProof.edge A _ hA.1 hA.2.1 hA.2.2).trans
    (GraphPolynomial.TraceProof.tr A)
