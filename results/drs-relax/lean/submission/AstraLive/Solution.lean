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
  by_cases h : N = 1
  · simpa [h] using hone z hz
  have hN₂ : 2 ≤ N := by omega
  have hℓ : 0 ≤ ℓ := by linarith only [hlo]
  have hcap : ℓ ≤ 81 / 50 := by
    nlinarith only [hφ, hhi, sq_nonneg (φ - 81 / 50)]
  have tail : ∀ k i : ℕ, 1 ≤ i → i + k + 1 = N →
      ∀ u : X, dom u →
        F (y N) ≤ E (1 + ((k : ℝ) + 1) * ℓ) (w i) u := by
    intro k
    induction k with
    | zero =>
        intro i hi hend u hu
        have hi' : i = N - 1 := by omega
        simpa [hi'] using htwo hN₂ u hu
    | succ k ih =>
        intro i hi hend u hu
        have hidx : i + 1 < N := by omega
        let t : ℝ := 1 + ((k : ℝ) + 1) * ℓ
        have ht : 1 + ℓ ≤ t := by
          dsimp [t]
          rw [add_mul, one_mul]
          exact add_le_add le_rfl
            (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) hℓ))
        have hJ : 5 ≤ 2 * t := by
          linarith only [ht, hlo]
        have hd : 0 < 2 * t + 2 * ℓ - 1 := by
          linarith only [ht, hlo]
        have hv : dom (nextComparator ℓ t u (y i)) := by
          unfold nextComparator
          apply hdom u (y i) hu (hy i hi hidx)
          · exact div_nonneg hℓ hd.le
          · apply (div_le_iff₀ hd).2
            linarith only [ht, hlo]
        have hstep := hearly hlo hcap i hi hidx t ht hJ u hu hv
        have htail := ih (i + 1) (by omega) (by omega)
          (nextComparator ℓ t u (y i)) hv
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact htail.trans hstep
  have hfinal := tail (N - 2) 1 le_rfl (by omega) z hz
  rw [show N - 1 = (N - 2).succ by omega, Nat.cast_succ]
  exact hfinal

end Convex19
