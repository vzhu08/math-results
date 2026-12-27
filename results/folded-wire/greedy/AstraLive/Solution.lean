import AstraLive.Threshold

open Finset

theorem FoldedWire.greedy
    {E : Type*} [Fintype E]
    (a d : E → ℝ) (B : ℝ) (ha : ∀ e, 0 ≤ a e)
    (hd : ∀ e, 0 ≤ d e) (hb : 0 ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ (t = 0 ∨ ∃ e, d e = t) ∧
      ∃ r : E → ℝ, (∀ e, 0 ≤ r e ∧ r e ≤ a e) ∧ (∑ e, r e) ≤ B ∧
        (∑ e, d e * (a e - r e)) = (∑ e, min t (d e) * a e) - t * B ∧
        ∀ (v : E → ℝ), (∀ e, 0 ≤ v e ∧ v e ≤ a e) → (∑ e, v e) ≤ B →
          ∀ u : ℝ, 0 ≤ u →
            (∑ e, min u (d e) * a e) - u * B ≤ ∑ e, d e * (a e - v e) := by
  exact FoldedWire.threshold a d B ha hd hb
