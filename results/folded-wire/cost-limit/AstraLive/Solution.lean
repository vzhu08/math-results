import AstraLive.CostBound

open Filter

theorem FoldedWire.cost_limit
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (g D : X → ℝ) (hg : Continuous g) (hD : Continuous D)
    (ρ : ℝ) (feasible : ∃ x, D x ≤ ρ)
    (cost err : ℕ → ℝ)
    (small : Filter.Tendsto err Filter.atTop (nhds 0))
    (necessary : ∀ x, D x ≤ ρ → ∀ a : ℝ, a < g x →
      ∃ N : ℕ, ∀ n, N ≤ n → a ≤ cost n)
    (sufficient : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ x, D x ≤ ρ + err n ∧ cost n ≤ g x + ε) :
    ∃ x, D x ≤ ρ ∧ (∀ y, D y ≤ ρ → g y ≤ g x) ∧
      Filter.Tendsto cost Filter.atTop (nhds (g x)) := by
  exact FoldedWire.costBound g D hg hD ρ feasible cost err small necessary sufficient
