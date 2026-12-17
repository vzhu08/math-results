import AstraLive.Defs

/-! A cross-Gram realization that removes diagonal entries on both sides. -/
noncomputable section
open Matrix Finset ComplexConjugate
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Wiener
variable {n : ℕ}

private lemma energy (v : V n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

private lemma dilation {X : Mat n} (hx : contract X) :
    ∃ Y : Mat n, Xᴴ * X + Yᴴ * Y = 1 := by
  have hp : (1 - Xᴴ * X).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact isHermitian_one.sub (isHermitian_conjTranspose_mul_self X)
    intro v
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
      ← star_mulVec, energy, energy, sub_nonneg]
    exact_mod_cast hx v
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  exact ⟨Y, by rw [star_eq_conjTranspose] at hY; rw [← hY]; abel⟩

abbrev Space (n : ℕ) := EuclideanSpace ℂ (V n ⊕ V n)

private lemma gram {X : Mat n} (hx : contract X) :
    ∃ u v : V n → Space n, (∀ i j, ⟪u i, u j⟫_ℂ = if i = j then 1 else 0) ∧
      (∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) ∧
      (∀ i j, ⟪u i, v j⟫_ℂ = X i j) := by
  obtain ⟨Y, hY⟩ := dilation hx
  let u : V n → Space n := fun i => WithLp.toLp 2 (Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0))
  let v : V n → Space n := fun j => WithLp.toLp 2 (Sum.elim (fun i => X i j) (fun i => Y i j))
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro i j
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, eq_comm]
  · intro i j
    have h := congrArg (fun M : Mat n => M i j) hY
    change (Xᴴ * X + Yᴴ * Y) i j = (1 : Mat n) i j at h
    rw [Matrix.one_apply] at h
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
      Matrix.mul_apply, mul_comm] using h
  · intro i j
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]

private lemma residual_norm (x y : Space n) (z : ℂ) (hx : ⟪x,x⟫_ℂ = 1)
    (hy : ⟪y,y⟫_ℂ = 1) (h : ⟪y,x⟫_ℂ = z) :
    ‖x - z • y‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
  have h' : ⟪x,y⟫_ℂ = conj z := by rw [← h, inner_conj_symm]
  have e : ⟪x - z • y, x - z • y⟫_ℂ = ↑(1 - ‖z‖ ^ 2 : ℝ) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hx, hy,
      h, h', Complex.sq_norm, Complex.ofReal_sub, Complex.ofReal_one, Complex.normSq_eq_conj_mul_self]
    ring
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e

theorem residuals {X : Mat n} (hx : contract X) (h0 : ∀ i j, j < i → X i j = 0) :
    ∃ u v : V n → Space n,
      (∀ i, ‖u i‖ ^ 2 = 1 - ‖X i i‖ ^ 2) ∧
      (∀ i, ‖v i‖ ^ 2 = 1 - ‖X i i‖ ^ 2) ∧
      ∀ i j, i < j → ⟪u i, v j⟫_ℂ = X i j := by
  obtain ⟨u,v,hu,hv,huv⟩ := gram hx
  refine ⟨fun i => u i - conj (X i i) • v i, fun i => v i - X i i • u i, ?_, ?_, ?_⟩
  · intro i
    have h : ⟪v i,u i⟫_ℂ = conj (X i i) := by rw [← huv, inner_conj_symm]
    simpa using residual_norm _ _ _ (by rw [hu, ite_eq_left rfl]) (by rw [hv, ite_eq_left rfl]) h
  · intro i
    exact residual_norm _ _ _ (by rw [hv, ite_eq_left rfl]) (by rw [hu, ite_eq_left rfl]) (huv i i)
  · intro i j hij
    have h : ⟪v i,u j⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, h0 j i hij, map_zero]
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hu, hv, huv, h, hij.ne]

end Wiener
