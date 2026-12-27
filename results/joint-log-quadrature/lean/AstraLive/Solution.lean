import AstraLive.Minimax
import AstraLive.MomentBounds

open MeasureTheory

theorem LogMoment.common_denominator
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ : ℝ)
    (hr : 0 ≤ ρ) (hsmall : ρ ≤ 1 / 16)
    (hsupp : ∀ᵐ t ∂μ, |t| ≤ ρ) (hmean : (∫ t, t ∂μ) = 0) :
    let s := ∫ t, t ^ 2 ∂μ
    let U := ∫ t, (1 + t)⁻¹ ∂μ
    let V := ∫ t, ((1 + t)⁻¹) ^ 2 ∂μ
    let d := 1 - 4 * s / 3
    let F := fun y : ℝ => max |y * U - 1| |y ^ 2 * V - 1|
    0 ≤ s ∧ s ≤ ρ ^ 2 ∧ 0 < d ∧
    |d * U - 1 + s / 3| ≤ 2 * ρ * s ∧
    |d ^ 2 * V - 1 - s / 3| ≤ 5 * ρ * s ∧
    F d ≤ (1 / 3 + 5 * ρ) * s ∧
    (∀ y : ℝ, 0 ≤ y → (1 / 3 - 5 * ρ) * s ≤ F y) := by
  obtain ⟨hs, hsr, hU, hV⟩ := LogMoment.moment_bounds μ ρ hsmall hsupp hmean
  exact LogMoment.minimax ρ _ _ _ hr hsmall hs hsr hU hV
