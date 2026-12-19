import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- E 0 is a placeholder when finite0 is false. The value g 0 is unrestricted.
theorem ProximalGradient.variableStepScalarBounds
    (n : ℕ) (hn : 0 < n) (μ L : ℝ) (hμ : 0 ≤ μ) (hL : μ < L)
    (t u a B S r E g : ℕ → ℝ) (finite0 : Prop)
    (ht : ∀ i, i < n → 0 < t (i+1) ∧ t (i+1) ≤ 1 / L)
    (hu : ∀ i, i < n → u (i+1) = t (i+1) / (1 - μ * t (i+1)))
    (ha : ∀ i, i < n → a (i+1) = 1 + μ * u (i+1))
    (hB0 : B 0 = 1) (hS0 : S 0 = 0)
    (hB : ∀ i, i < n → B (i+1) = a (i+1) * B i)
    (hS : ∀ i, i < n → S (i+1) = S i + u (i+1) * B i)
    (hr : ∀ i, i ≤ n → 0 ≤ r i)
    (hE : ∀ i, i ≤ n → (0 < i ∨ finite0) → 0 ≤ E i)
    (hg : ∀ i, 0 < i → i ≤ n → 0 ≤ g i)
    (hradius : ∀ i, i < n → 2 * u (i+1) * E (i+1) + a (i+1) * r (i+1)^2 +
      u (i+1)^2 * g (i+1)^2 ≤ r i ^ 2)
    (hdrop : ∀ i, i < n → (0 < i ∨ finite0) →
      u (i+1) * (1 + a (i+1)) * g (i+1)^2 ≤ 2 * (E i - E (i+1)))
    (hcontract : ∀ i, i < n → 0 < i → a (i+1) * g (i+1) ≤ g i)
    (hterminal : 2 * E n ≤ 2 * g n * r n - μ * r n ^ 2) :
    2 * S n * E n + B n * r n ^ 2 + S n ^ 2 * g n ^ 2 ≤ r 0 ^ 2 ∧
    (finite0 → S n * (1 + B n) * g n ^ 2 ≤ 2 * (E 0 - E n)) ∧
    E n ≤ r 0 ^ 2 / (2 * S n * (1 + B n)) ∧
    g n ≤ r 0 / S n ∧
    (finite0 → g n ^ 2 ≤ 2 * E 0 / (S n * (1 + B n))) := by
  sorry
