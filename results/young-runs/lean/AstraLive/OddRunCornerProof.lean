import AstraLive.OddRunCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace YoungRuns

theorem corner_bounds_H :
    (29 / 10 < cornerOriginH ∧ cornerOriginH < 3) ∧
    (146 / 1000 < cornerPairingH ∧ cornerPairingH < 147 / 1000) ∧
    (9 / 1000 < cornerTailSqH ∧ cornerTailSqH < 1 / 100) := by
  have h2l : (1414213562373 : ℝ) / 10 ^ 12 < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2u : Real.sqrt 2 < (1414213562374 : ℝ) / 10 ^ 12 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h5l : (2236067977499 : ℝ) / 10 ^ 12 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h5u : Real.sqrt 5 < (2236067977500 : ℝ) / 10 ^ 12 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h10l : (3162277660168 : ℝ) / 10 ^ 12 < Real.sqrt 10 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h10u : Real.sqrt 10 < (3162277660169 : ℝ) / 10 ^ 12 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold cornerOriginH cornerPairingH cornerTailSqH
  exact ⟨⟨by linarith only [h2l, h5u, h10u], by linarith only [h2u, h5l, h10l]⟩,
    ⟨by linarith only [h10u], by linarith only [h10l]⟩,
    ⟨by linarith only [h2u, h5l, h10u], by linarith only [h2l, h5u, h10l]⟩⟩

/-- Given the two corner error estimates with the H constants, both outputs
are strictly positive. The error estimates are hypotheses of this lemma. -/
theorem corner_nonvanishing_H {origin pairing : ℝ}
    (ho : (origin - cornerOriginH) ^ 2 ≤ 72 * cornerTailSqH)
    (hp : |pairing - cornerPairingH| ≤ 12 * cornerTailSqH) :
    0 < origin ∧ 0 < pairing := by
  obtain ⟨⟨hOrigin, _⟩, ⟨hPair, _⟩, ⟨_, hB⟩⟩ := corner_bounds_H
  constructor
  · by_contra! hz
    have hdiff : 29 / 10 < cornerOriginH - origin := by linarith only [hz, hOrigin]
    have hsq := mul_self_lt_mul_self (show (0 : ℝ) ≤ 29 / 10 by norm_num) hdiff
    nlinarith only [hsq, ho, hB]
  · have hl := (abs_le.mp hp).1
    linarith only [hl, hPair, hB]

end YoungRuns
