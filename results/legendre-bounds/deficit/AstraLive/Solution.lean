import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped ENNReal

namespace LegendreDeficit

theorem all_node {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : Ω → ℝ)
    (hR : ∀ᵐ ω ∂μ, 0 < R ω)
    (B : ℝ → ℝ) (K : ℝ)
    (hform : ∀ v, 0 < v → v ≤ 1 →
      B v = ∫ ω, v * R ω / (v + R ω) ∂μ)
    (hint : ∀ v, 0 < v → v ≤ 1 →
      Integrable (fun ω => v * R ω / (v + R ω)) μ)
    (hcenter : B 1 < K) :
    ∀ v, 0 < v → v ≤ 1 → 0 < B v ∧ B v ≤ B 1 ∧ B v < K := by
  intro v hv hv1
  have hpos : ∀ᵐ ω ∂μ, 0 < v * R ω / (v + R ω) := by
    filter_upwards [hR] with ω hω
    positivity
  have hBpos : 0 < B v := by
    rw [hform v hv hv1]
    apply (integral_pos_iff_support_of_nonneg_ae
      (hpos.mono fun _ h => h.le) (hint v hv hv1)).2
    have hs : Function.support (fun ω => v * R ω / (v + R ω)) =ᵐ[μ]
        Set.univ := by
      filter_upwards [hpos] with ω hω
      constructor
      · intro _
        exact Set.mem_univ ω
      · intro _
        change v * R ω / (v + R ω) ≠ 0
        exact hω.ne'
    rw [measure_congr hs, measure_univ]
    exact zero_lt_one
  have hle : B v ≤ B 1 := by
    rw [hform v hv hv1, hform 1 zero_lt_one le_rfl]
    apply integral_mono_ae (hint v hv hv1) (hint 1 zero_lt_one le_rfl)
    filter_upwards [hR] with ω hω
    apply (div_le_div_iff₀ (by positivity : 0 < v + R ω)
      (by positivity : 0 < 1 + R ω)).2
    nlinarith [mul_le_mul_of_nonneg_right hv1 (sq_nonneg (R ω))]
  exact ⟨hBpos, hle, hle.trans_lt hcenter⟩

end LegendreDeficit
