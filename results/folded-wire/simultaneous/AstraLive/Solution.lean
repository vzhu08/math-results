import AstraLive.Radices

open Finset

theorem FoldedWire.simultaneous
    {I : Type*} [Fintype I] (C : I → ℕ) (m h Q : ℕ)
    (hm : 2 ≤ m) (hQ : 2 ≤ Q) (hmQ : m ∣ Q)
    (hh : Q ^ (2 * (∏ i, (C i + 1)) + 1) ≤ h) :
    ∃ (w : I → ℕ) (p : ℕ),
      (∑ i, w i * C i) + 1 = (∏ i, (C i + 1)) ∧
      ∀ a b : I → ℕ, (∀ i, a i ≤ C i) → (∀ i, b i ≤ C i) →
        ∃ z : ℤ,
          (Q : ℤ) * |(p : ℤ) * (Q : ℤ) ^ (∑ i, w i * (a i + (C i - b i))) +
            (m : ℤ) * (h : ℤ) * z - (if (∀ i, a i = b i) then (h : ℤ) else 0)| ≤ (h : ℤ) := by
  exact FoldedWire.radices C m h Q hm hQ hmQ hh
