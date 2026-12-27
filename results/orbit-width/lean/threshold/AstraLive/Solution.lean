import AstraLive.Crossing

theorem OrbitWidth.threshold
    (L a : ℕ) (ha : 0 < a) (h s : ℕ → ℕ)
    (hpos : ∀ i, i < L → 0 < h i)
    (haDiv : ∀ i, i < L → h i ∣ a)
    (hsDiv : ∀ i, i < L → h i ∣ s i)
    (start : a ≤ s 0) (finish : s L = 0)
    (down : ∀ i, i < L → s i ≤ s (i+1) + 1) :
    (∑ j ∈ Finset.range a, 1 / (Nat.gcd (j+1) a : ℝ)) +
      ((L : ℝ) - a) / (a : ℝ) ≤
        ∑ i ∈ Finset.range L, 1 / (h i : ℝ) := by
  exact OrbitWidth.crossing L a ha h s hpos haDiv hsDiv start finish down
