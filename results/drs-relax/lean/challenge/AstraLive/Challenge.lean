import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace Convex19

variable {X : Type*} [Add X] [Sub X] [SMul ℝ X]

noncomputable def nextComparator (ℓ t : ℝ) (z y : X) : X :=
  z + (ℓ / (2 * t + 2 * ℓ - 1)) • (y - z)

/-- Glue the earlier energy comparisons to the two-step terminal estimate.
The bounds on ℓ select the positive root of φ² = 1 + φ. -/
theorem glue_last_gap
    (ℓ φ : ℝ)
    (hφ : φ ^ 2 = 1 + φ)
    (hlo : 25 / 16 ≤ ℓ) (hhi : ℓ ≤ φ)
    (N : ℕ) (hN : 1 ≤ N)
    (F : X → ℝ) (E : ℝ → X → X → ℝ)
    (w y : ℕ → X) (dom : X → Prop)
    (hdom : ∀ u v : X, dom u → dom v →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → dom (u + s • (v - u)))
    (hy : ∀ i : ℕ, 1 ≤ i → i + 1 < N → dom (y i))
    (hone : ∀ u : X, dom u → F (y 1) ≤ E 1 (w 1) u)
    (htwo : 2 ≤ N → ∀ u : X, dom u →
      F (y N) ≤ E (1 + ℓ) (w (N - 1)) u)
    (hearly : 25 / 16 ≤ ℓ → ℓ ≤ 81 / 50 →
      ∀ i : ℕ, 1 ≤ i → i + 1 < N →
      ∀ t : ℝ, 1 + ℓ ≤ t → 5 ≤ 2 * t →
      ∀ u : X, dom u → dom (nextComparator ℓ t u (y i)) →
        E t (w (i + 1)) (nextComparator ℓ t u (y i)) ≤
          E (t + ℓ) (w i) u)
    (z : X) (hz : dom z) :
    F (y N) ≤ E (1 + ((N - 1 : ℕ) : ℝ) * ℓ) (w 1) z := by
  sorry

end Convex19
