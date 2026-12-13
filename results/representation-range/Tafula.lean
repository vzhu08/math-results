module

public import Tafula.Growth
public import Tafula.Triples

@[expose] public section
namespace Tafula
open Real MeasureTheory

/-- Negative answer to the range question after Theorem 1.4 for h=3,
    with all coefficients one. Only the values on [1,∞) are needed. -/
theorem counterexample :
    ∃ g : ℝ → ℝ, MonotoneOn g (Set.Ici 1) ∧
      (∀ x : ℝ, 1 ≤ x → 0 < g x ∧ g x ≤ x ∧ x * log x ≤ 8 * g x^3 ∧
        IntervalIntegrable g volume 1 x ∧
        IntervalIntegrable (fun t => g t / t) volume 1 x) ∧
      (∀ x : ℝ, 2 ≤ x → g x / 4 ≤ (∫ t in (1:ℝ)..x, g t / t) ∧
        (∫ t in (1:ℝ)..x, g t / t) ≤ 8 * g x) ∧
      (∀ A : Set ℕ, ¬ Fits A g) := by
  refine ⟨f, f_mono, ?_, fun _ => regularity, no_triples⟩
  intro x hx
  refine ⟨f_pos hx, f_le hx, logarithm_bound hx, ?_, integrable hx⟩
  apply MonotoneOn.intervalIntegrable
  apply f_mono.mono
  rw [Set.uIcc_of_le hx]
  exact Set.Icc_subset_Ici_self

end Tafula

#print axioms Tafula.obstruction
#print axioms Tafula.regularity
#print axioms Tafula.no_triples
#print axioms Tafula.counterexample
