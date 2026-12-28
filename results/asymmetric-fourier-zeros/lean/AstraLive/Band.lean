import AstraLive.BandSample
import AstraLive.BandGap

open AsymmetricFourier.BandAux

theorem AsymmetricFourier.Band :
    ∀ δ : ℝ, 1 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ T : ℝ, 0 < T → ∀ E : Finset ℝ,
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ T * |x - y|) →
    ∀ a ∈ E, ∃ n : ℕ, ∃ w : Fin n → ℂ, ∃ u : Fin n → ℝ,
      (∀ j, |u j| ≤ T / 2) ∧ (∑ j, ‖w j‖) ≤ C ∧
      ∀ x ∈ E, (∑ j, w j * Complex.exp ((2 : ℂ) * Real.pi * Complex.I * u j * x)) =
        if x = a then 1 else 0 := by
  intro δ hδ
  refine ⟨1 / (1 - 1/δ^2), div_pos zero_lt_one (gap_pos hδ), ?_⟩
  intro T hT E hE a ha
  let b : E := ⟨a,ha⟩
  let u (x : E) := T * x.val
  have hs (x y : E) (hne : x ≠ y) : δ ≤ |u x - u y| := by
    unfold u
    rw [← mul_sub, abs_mul, abs_of_pos hT]
    exact hE _ x.property _ y.property (fun h => hne (Subtype.ext h))
  obtain ⟨v,hv,hsol⟩ := solve hδ u hs b
  obtain ⟨n,α,t,hα,hm,ht,hker⟩ := sample b u
  let w (j : Fin n) := (α j : ℂ) * ∑ y : E, wave (-(u y)) (t j) * v y
  let z (j : Fin n) := T * t j / Real.pi
  refine ⟨n,w,z,?_,?_,?_⟩
  · intro j
    have hb := abs_le.mpr (show -(Real.pi / 2) ≤ t j ∧ t j ≤ Real.pi / 2 from ht j)
    unfold z
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    nlinarith
  · apply le_trans _ hv
    calc
      _ ≤ ∑ j, α j * ∑ y, ‖v y‖ := by
        apply Finset.sum_le_sum
        intro j _
        unfold w
        rw [norm_mul, Complex.norm_of_nonneg (hα j)]
        apply mul_le_mul_of_nonneg_left _ (hα j)
        simpa only [norm_mul, wave_norm, one_mul] using
          norm_sum_le Finset.univ (fun y : E => wave (-(u y)) (t j) * v y)
      _ = _ := by rw [← Finset.sum_mul, hm, one_mul]
  intro x hx
  let X : E := ⟨x,hx⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hexp (j : Fin n) (y : E) :
      wave (-(u y)) (t j) * Complex.exp (2 * Real.pi * Complex.I * z j * x) =
        wave (u X - u y) (t j) := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    unfold z u X
    push_cast
    field_simp
    ring
  calc
    _ = ∑ j, ∑ y : E, ((α j : ℂ) * wave (u X - u y) (t j)) * v y := by
      apply Finset.sum_congr rfl
      intro j _
      unfold w
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [← hexp]
      ring
    _ = ∑ y : E, kernel (u X - u y) * v y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [hker, Finset.sum_mul]
    _ = _ := by
      rw [hsol]
      simp [X,b]
