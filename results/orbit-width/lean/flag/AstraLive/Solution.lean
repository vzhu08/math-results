import AstraLive.FlagTable

theorem OrbitWidth.flag
    (b m : ℕ) (hb : 0 < b) (hm : 0 < m) :
    let V := fun (i j k : ℕ) =>
      (b : ℤ) * m - 1 - (b : ℤ) * k + i -
        (if k = 0 ∧ j < i then (b : ℤ) * m else 0)
    (∀ i j k : ℕ, i < b → j < b → k < m →
      V (i + 1) j k - V i j k =
        1 - (if k = 0 ∧ j = i then (b : ℤ) * m else 0)) ∧
    (∀ j k : ℕ, j < b → k < m →
      V b j k = V 0 j ((k + m - 1) % m)) ∧
    (∀ i j j' k : ℕ, i < b → j < b → j' < b → k < m →
      j / Nat.gcd i b = j' / Nat.gcd i b → V i j k = V i j' k) := by
  exact OrbitWidth.flagTable b m hb hm
