import AstraLive.SharpBound

theorem Erdos889Sharp.reduction
    (prior : ∀ n : ℕ, 330 < n →
      (∀ k : ℕ, 1 ≤ k → ((n + k).primeFactors.filter (fun p => k < p)).card ≤ 1) →
      210 ∣ n ∧ n < 2 ^ (2 ^ 21 : ℕ))
    (primorial : (2 : ℕ) ^ (2 ^ 21 : ℕ) ≤
      ∏ q ∈ (Finset.range 1500001).filter Nat.Prime, q)
    (certificate : ∀ n p k : ℕ, 0 < n → n < 2 ^ (2 ^ 21 : ℕ) →
      p.Prime → 11 ≤ p → p ≤ 1500000 → ¬ p ∣ n →
      (∀ q : ℕ, q.Prime → q < p → q ∣ n) →
      1 ≤ k → k < p → p ∣ n + k →
      (n + k).primeFactors = insert p k.primeFactors →
      ∃ j : ℕ, 1 ≤ j ∧ (j ≤ 5040 ∨ j = 2 * k) ∧
        1 < ((n + j).primeFactors.filter (fun r => j < r)).card) :
    (∀ k : ℕ, 1 ≤ k → ((330 + k).primeFactors.filter (fun p => k < p)).card ≤ 1) ∧
    (∀ n : ℕ, 330 < n → ∃ k : ℕ, 1 ≤ k ∧
      1 < ((n + k).primeFactors.filter (fun p => k < p)).card) := by
  exact Erdos889Sharp.sharpBound prior primorial certificate
