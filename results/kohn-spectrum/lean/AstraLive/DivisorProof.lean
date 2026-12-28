import AstraLive.Divisor

theorem SpectralGeometry.kohnDivisorInversion :
    ∀ (k m : ℕ), 0 < k →
    ∀ (A B C : Fin m → ℂ) (R S : Fin m → ℕ),
      (∀ i, A i ^ k = 1 ∧ B i ^ k = 1 ∧ orderOf (A i) = orderOf (B i)) →
      let f := fun a b : ℕ =>
        ∑ i : Fin m, C i * (a : ℂ) ^ R i * (b : ℂ) ^ S i * A i ^ a * B i ^ b
      (∀ a b : ℕ, f a b = f b a) →
      (∀ n : ℕ, 0 < n → (∑ a ∈ n.divisors, f a (n / a)) = 0) →
      ∀ a b : ℕ, f a b = 0 := by
  intro k m hk A B C R S he
  exact Kohn.invert k hk A B C R S he
