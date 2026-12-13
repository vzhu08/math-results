import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DigitMoments

theorem rank_le_half {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℚ)
    (h : ∀ j : κ, ∃ u : κ → ℚ, u j ≠ 0 ∧
      A * Matrix.diagonal u * A.transpose = 0) :
    2 * A.rank ≤ Fintype.card κ := by
  have entry (x : κ → ℚ) (a b : ι) :
      (A * Matrix.diagonal x * A.transpose) a b =
        ∑ i : κ, A a i * x i * A b i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hgood : ∀ s : Finset κ, ∃ u : κ → ℚ,
      (∀ i ∈ s, u i ≠ 0) ∧ A * Matrix.diagonal u * A.transpose = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨0, by simp, by simp⟩
    | @insert j s _ ih =>
        obtain ⟨u, hu, huA⟩ := ih
        obtain ⟨v, hv, hvA⟩ := h j
        obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
          (Finset.univ.image (fun i : κ => -u i / v i))
        have havoid (i : κ) (hne : v i ≠ 0) :
            u i + c * v i ≠ 0 := by
          intro he
          apply hc
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
          apply (div_eq_iff hne).mpr
          linarith only [he]
        refine ⟨fun i => u i + c * v i, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with hij | his
          · subst i
            exact havoid j hv
          · by_cases hvi : v i = 0
            · simpa [hvi] using hu i his
            · exact havoid i hvi
        · ext a b
          calc
            _ = (A * Matrix.diagonal u * A.transpose) a b +
                c * (A * Matrix.diagonal v * A.transpose) a b := by
              simp only [entry]
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
            _ = _ := by simp [huA, hvA]
  obtain ⟨u, hu, hzero⟩ := hgood Finset.univ
  have hne (i : κ) : u i ≠ 0 := hu i (Finset.mem_univ i)
  let B := A * Matrix.diagonal u
  let C := Matrix.diagonal (fun i => (u i)⁻¹)
  have hBC : B * C = A := by
    ext a i
    simp only [B, C, Matrix.mul_diagonal]
    rw [mul_assoc, mul_inv_cancel₀ (hne i), mul_one]
  have hBA : B * A.transpose = 0 := hzero
  have hrange : LinearMap.range A.mulVecLin ≤
      LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨C.mulVec x, ?_⟩
    change B.mulVec (C.mulVec x) = A.mulVec x
    rw [Matrix.mulVec_mulVec, hBC]
  have hker : LinearMap.range A.transpose.mulVecLin ≤
      LinearMap.ker B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change B.mulVec (A.transpose.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hBA, Matrix.zero_mulVec]
  have hr : A.rank ≤ Module.finrank ℚ (LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hrange
  have hk : A.transpose.rank ≤ Module.finrank ℚ (LinearMap.ker B.mulVecLin) :=
    Submodule.finrank_mono hker
  rw [Matrix.rank_transpose] at hk
  calc
    2 * A.rank = A.rank + A.rank := two_mul _
    _ ≤ Module.finrank ℚ (LinearMap.range B.mulVecLin) +
        Module.finrank ℚ (LinearMap.ker B.mulVecLin) :=
      Nat.add_le_add hr hk
    _ = Module.finrank ℚ (κ → ℚ) :=
      LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    _ = Fintype.card κ := by simp

end DigitMoments
