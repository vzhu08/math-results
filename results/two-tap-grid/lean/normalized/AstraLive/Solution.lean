import AstraLive.Grid

theorem TwoTapGrid.normalized_grid_bound
    (n k M : ℕ) (hn : 2 ≤ n) (hk : 0 < k) :
    ∃ H : ℕ, ∀ (q : ℕ) (D : ℤ), 0 < q → 0 < D →
    ∀ (a b : Fin (n+k) → ℤ) (u v : Fin (n+k) → Fin n → ℤ),
    (∀ i j : Fin n, (∑ t, a t * u t i * v t j) = if i = j then D else 0) →
    (∀ i j : Fin n, (∑ t, b t * u t i * v t j) =
      if i.val = j.val + 1 then D else 0) →
    (∀ t : Fin (n+k), n ≤ t.val → a t = 0) →
    (∀ t : Fin (n+k), t.val < n →
       ∃ z : ℤ, |z| ≤ (M : ℤ) ∧ (q : ℤ) * b t = z * a t) →
    (∀ i j : Fin (n+k), i.val < n → j.val < n → b i = 0 → b j = 0 → i = j) →
    (q : ℤ)^((n+k-2)/k) ≤ (H : ℤ) * D := by
  exact GridProof.normalized n k M hn hk
