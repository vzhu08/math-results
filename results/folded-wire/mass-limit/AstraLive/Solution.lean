import AstraLive.MassBound

open Filter

theorem FoldedWire.mass_limit
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (D H L A : X → ℝ) (hD : Continuous D) (hL : Continuous L) (hA : Continuous A)
    (cancel : ∀ x, D x + H x = L x)
    (r : ℝ) (hr : 0 ≤ r) (M : ℕ → Set X)
    (dense : ∀ x, ∃ u : ℕ → X, (∀ n, u n ∈ M n) ∧
      Filter.Tendsto u Filter.atTop (nhds x))
    (score scale err : ℕ → ℝ) (hs : ∀ n, 0 < score n) (hc : ∀ n, 0 < scale n)
    (small : Filter.Tendsto err Filter.atTop (nhds 0))
    (upper : ∀ n, ∃ x, score n ≤ Real.exp (-(scale n) *
      (D x + max 0 (max 0 (H x + A x) - r) - err n)))
    (lower : ∀ n, ∀ x ∈ M n, Real.exp (-(scale n) *
      (D x + max 0 (max 0 (H x + A x) - r) + err n)) ≤ score n) :
    ∃ x, (∀ y, max (D x) (L x + A x - r) ≤ max (D y) (L y + A y - r)) ∧
      Filter.Tendsto (fun n => -Real.log (score n) / scale n)
        Filter.atTop (nhds (max (D x) (L x + A x - r))) := by
  exact FoldedWire.massBound D H L A hD hL hA cancel r hr M dense score scale err hs hc small upper lower
