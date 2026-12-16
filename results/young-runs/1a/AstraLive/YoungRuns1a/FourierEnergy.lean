import AstraLive.YoungRuns1a.FiniteTransform
import AstraLive.YoungRuns1a.QuadrantGap

namespace YoungRuns1a
open MeasureTheory
noncomputable section

/-- Twice the real part of the elementary symbol, in turns. -/
def spectralWeight (θ : Angle) :=
  ∑ i : Fin 3, ‖1 - star (mode (direction .xyz (step i)) θ)‖^2

theorem spectralWeight_nonneg (θ : Angle) : 0 ≤ spectralWeight θ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem spectralWeight_perm (θ : Angle) (r : Order3) :
    spectralWeight θ = ∑ i : Fin 3, ‖1 - star (mode (direction r (step i)) θ)‖^2 := by
  cases r <;> simp [spectralWeight, Fin.sum_univ_three, step, direction, freq] <;> ring

theorem spectralWeight_identity {u : Lattice} (hu : FiniteInput u) (r : Order3) (θ : Angle) :
    spectralWeight θ * ‖transform (shiftedFreq r) u θ‖^2 =
      ∑ i : Fin 3, ‖transform (shiftedFreq r) (u - shift (step i) u) θ‖^2 := by
  rw [spectralWeight_perm θ r, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [transform_sub hu (hu.shifted _), transform_shift, mul_comm, ← mul_pow, ← norm_mul,
    mul_sub, mul_one]

theorem transform_energy {u : Lattice} (hu : FiniteInput u) (r : Order3) :
    (∫ θ, spectralWeight θ * ‖transform (shiftedFreq r) u θ‖^2 ∂torus) =
      ∑ i : Fin 3, ‖u - shift (step i) u‖^2 := by
  simp only [spectralWeight_identity hu]
  rw [integral_finsetSum _ (fun _ _ => transform_integrable (hu.sub (hu.shifted _)) _)]
  exact Finset.sum_congr rfl fun _ _ =>
    transform_parseval (hu.sub (hu.shifted _)) _ (shifted_injective r)

theorem sum_sq_six (f : Order3 → ℂ) :
    ‖∑ r, sign3 r * f r‖^2 ≤ 6 * ∑ r, ‖f r‖^2 := by
  have h : ‖∑ r, sign3 r * f r‖ ≤ ∑ r, ‖f r‖ := by
    simpa only [norm_mul, sign3_norm, one_mul] using
      norm_sum_le (Finset.univ : Finset Order3) (fun r => sign3 r * f r)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Order3)
    (fun _ => (1:ℝ)) (fun r => ‖f r‖)
  simp [card_order3] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hs

def signedTransform (u : Lattice) (θ : Angle) :=
  ∑ r, sign3 r * transform (shiftedFreq r) u θ

theorem weighted_bound {u : Lattice} (hu : FiniteInput u) :
    (∫ θ, spectralWeight θ * ‖signedTransform u θ‖^2 ∂torus) ≤
      36 * ∑ i : Fin 3, ‖u - shift (step i) u‖^2 := by
  let f (r : Order3) (θ : Angle) := spectralWeight θ * ‖transform (shiftedFreq r) u θ‖^2
  have hf (r : Order3) : Integrable (f r) torus := by
    simp only [f, spectralWeight_identity hu]
    exact integrable_finsetSum _ fun _ _ => transform_integrable (hu.sub (hu.shifted _)) _
  have he : (∫ θ, 6 * ∑ r, f r θ ∂torus) = 36 * ∑ i : Fin 3, ‖u - shift (step i) u‖^2 := by
    rw [integral_const_mul, integral_finsetSum _ (fun r _ => hf r)]
    simp [f, transform_energy hu, card_order3]
    ring
  rw [← he]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun θ => mul_nonneg (spectralWeight_nonneg θ) (sq_nonneg _)
  · exact (integrable_finsetSum _ (fun r _ => hf r)).const_mul _
  · apply Filter.Eventually.of_forall
    intro θ
    simp only [f, signedTransform]
    rw [← Finset.mul_sum, mul_left_comm (6:ℝ)]
    exact mul_le_mul_of_nonneg_left (sum_sq_six _) (spectralWeight_nonneg θ)

end
end YoungRuns1a
