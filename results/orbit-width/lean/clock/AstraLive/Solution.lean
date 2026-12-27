import AstraLive.ClockSum

open scoped BigOperators Classical

theorem OrbitWidth.clock
    (d L : ℕ) (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ)
    (R : ℕ → Fin d → ℝ) (label : ℕ → Fin d) (h : ℕ → ℕ)
    (ends : ∑ x, R L x = ∑ x, R 0 x)
    (drift : ∀ i, i < L → ∀ x,
      δ - (if x = label i then (d : ℝ) * δ else 0) ≤ R (i + 1) x - R i x)
    (fibers : ∀ i, i < L → ∀ y : ℝ,
      h i ∣ (Finset.univ.filter (fun x : Fin d => R i x = y)).card) :
    ∃ a : ℤ, ∀ i, i < L → (h i : ℤ) ∣ a - (i : ℤ) := by
  exact OrbitWidth.clockSum d L hd δ hδ R label h ends drift fibers
