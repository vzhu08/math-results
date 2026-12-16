import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace YoungRuns

open Filter Set
open scoped Topology

/-- The vanishing of a normalized one-sided remainder survives rescaling and
pairing against any eventually uniformly bounded weight on `[1,2]`.
In the weak differential equation the weight comes from the test function
and the rescaled differential operator. -/
theorem scaled_log_remainder_pairing {R : ℝ → ℂ} (W : ℝ → ℝ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hR : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hW : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (1 : ℝ) 2, ‖W η x‖ ≤ C) :
    Tendsto (fun η : ℝ => ∫ x in (1 : ℝ)..2, R (η * x) * W η x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hden : 0 < C + 1 := by linarith
  have hε' : 0 < ε / (C + 1) := div_pos hε hden
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖R x‖ < ε / (C + 1) := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hR _ hε'
  obtain ⟨b, hb, hclose⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hsmall
  filter_upwards [Ioo_mem_nhdsGT (show 0 < b / 2 by positivity), hW] with η hη hWη
  rw [dist_zero_right]
  have hnorm :
      ‖∫ x in (1 : ℝ)..2, R (η * x) * W η x‖ ≤ ε / (C + 1) * C := by
    have hbound (x : ℝ) (hx : x ∈ uIoc (1 : ℝ) 2) :
        ‖R (η * x) * W η x‖ ≤ ε / (C + 1) * C := by
      rw [uIoc_of_le (by norm_num)] at hx
      have hxpos : 0 < x := zero_lt_one.trans hx.1
      have hηx : η * x ∈ Ioo 0 b := by
        refine ⟨mul_pos hη.1 hxpos, ?_⟩
        have h : η * x ≤ η * 2 := mul_le_mul_of_nonneg_left hx.2 hη.1.le
        linarith [hη.2]
      rw [norm_mul]
      exact mul_le_mul (hclose hηx).le (hWη x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) hε'.le
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    norm_num at hi
    exact hi
  refine hnorm.trans_lt ?_
  calc
    _ < ε / (C + 1) * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
    _ = ε := div_mul_cancel₀ ε hden.ne'

end YoungRuns
