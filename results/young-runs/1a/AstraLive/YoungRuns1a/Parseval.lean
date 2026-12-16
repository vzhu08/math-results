import AstraLive.YoungRuns1a.Torus
import AstraLive.YoungRuns1a.Orbit

namespace YoungRuns1a
open MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section

variable {ι : Type*}

def synth (s : Finset ι) (k : ι → Point) (c : ι → ℂ) (θ : Angle) :=
  ∑ i ∈ s, c i * mode (k i) θ

private theorem synth_sq (s : Finset ι) (k : ι → Point) (c : ι → ℂ) (θ : Angle) :
    synth s k c θ * conj (synth s k c θ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * mode (k i - k j) θ := by
  unfold synth
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, mode_sub]
  ring

theorem synth_integrable (s : Finset ι) (k : ι → Point) (c : ι → ℂ) :
    Integrable (fun θ => ‖synth s k c θ‖^2) torus := by
  have h : Integrable (fun θ => synth s k c θ * conj (synth s k c θ)) torus := by
    simp only [synth_sq]
    exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      (mode_integrable _).const_mul _
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using! h.re

theorem parseval (s : Finset ι) (k : ι → Point) (hk : Function.Injective k) (c : ι → ℂ) :
    (∫ θ, ‖synth s k c θ‖^2 ∂torus) = ∑ i ∈ s, ‖c i‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, synth_sq]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
    (mode_integrable _).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun _ _ => (mode_integrable _).const_mul _)]
  simp only [integral_const_mul, mode_integral, sub_eq_zero, hk.eq_iff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hne
    exact ite_eq_right hne.symm

/-- The shifted alternating column in the elementary reflection principle. -/
def alternant (p : ℕ × ℕ) (θ : Angle) : ℂ :=
  ∑ r : Order3, sign3 r * mode (strictFreq p r) θ

def elementary (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (θ : Angle) :=
  ∑ p ∈ s, c p * alternant p θ

theorem elementary_synth (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) :
    elementary s c = synth (s ×ˢ Finset.univ) (fun p => strictFreq p.1 p.2)
      (fun p => c p.1 * sign3 p.2) := by
  funext θ
  simp only [elementary, alternant, synth, Finset.sum_product, Finset.mul_sum, mul_assoc]

theorem elementary_parseval (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) :
    (∫ θ, ‖elementary s c θ‖^2 ∂torus) = 6 * ∑ p ∈ s, ‖c p‖^2 := by
  rw [elementary_synth, parseval _ _ strict_injective, Finset.sum_product]
  simp [sign3_norm, card_order3, Finset.mul_sum]

end
end YoungRuns1a
