import AstraLive.YoungRuns1a.LocalModelDefinition
import Mathlib.Tactic.Linarith

namespace YoungRuns1a

private theorem sqrt105_enclosure :
    (10246950765959 / 10^12 : ℝ) < Real.sqrt 105 ∧
      Real.sqrt 105 < (10246950765960 / 10^12 : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (105 : ℝ))
  have h₀ := Real.sqrt_nonneg 105
  constructor
  · by_contra! h
    have hsum : 0 ≤ 10246950765959 / 10^12 + Real.sqrt 105 := by positivity
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h) hsum]
  · by_contra! h
    have hsum : 0 ≤ Real.sqrt 105 + 10246950765960 / 10^12 := by positivity
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h) hsum]

theorem corner_value_enclosures :
    (77 / 10 < cornerOrigin ∧ cornerOrigin < 78 / 10) ∧
      (91 / 10 < cornerPairing ∧ cornerPairing < 92 / 10) ∧
      (147 / 1000 < cornerTailSq ∧ cornerTailSq < 148 / 1000) := by
  obtain ⟨hl, hu⟩ := sqrt105_enclosure
  unfold cornerOrigin cornerPairing cornerTailSq
  exact ⟨⟨by linarith only [hu], by linarith only [hl]⟩,
    ⟨by linarith only [hu], by linarith only [hl]⟩,
    ⟨by linarith only [hl], by linarith only [hu]⟩⟩

end YoungRuns1a
