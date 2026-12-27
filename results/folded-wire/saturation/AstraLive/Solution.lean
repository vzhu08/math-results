import AstraLive.Attainment
import AstraLive.Threshold

open Finset

theorem FoldedWire.saturation
    {E X : Type*} [Fintype E] [Nonempty X]
    (a d : E → ℝ) (ha : ∀ e, 0 < a e) (hd : ∀ e, 0 ≤ d e)
    (span : X → ℝ) (width : X → E → ℝ)
    (hs : ∀ x, 0 ≤ span x)
    (hw : ∀ x e, width x e ≤ min (span x) (d e))
    (zero : ∃ x, span x = 0 ∧ ∀ e, width x e = 0) :
    (∀ B : ℝ, 0 ≤ B → ∃ x : X, ∀ u : ℝ, 0 ≤ u →
      (∑ e, min u (d e) * a e) - u * B ≤
        (∑ e, width x e * a e) - span x * B) ↔
    (∀ j : E, ∃ x : X, span x = d j ∧ ∀ e, width x e = min (d j) (d e)) := by
  exact FoldedWire.attainment a d ha hd span width hs hw zero
