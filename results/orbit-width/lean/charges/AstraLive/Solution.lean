import AstraLive.PrimeCharge

open scoped BigOperators Classical

theorem OrbitWidth.charges
    (p s L n : ℕ) (hp : Nat.Prime p) (hlen : p ^ s ≤ L)
    (h : ℕ → ℕ) (size : ∀ i, i < L → h i ≤ L)
    (powers : ∀ i, i < L → ∃ k : ℕ, h i = p ^ k)
    (clock : ∃ a : ℤ, ∀ i, i < L → (h i : ℤ) ∣ a - (i : ℤ)) :
    ∑ j ∈ Finset.range (p ^ s), (n : ℝ) / (Nat.gcd j (p ^ s) : ℝ) ≤
      ∑ i ∈ Finset.range L, (n : ℝ) / (h i : ℝ) := by
  exact OrbitWidth.primeCharge p s L n hp hlen h size powers clock
