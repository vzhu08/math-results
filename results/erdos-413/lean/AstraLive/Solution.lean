import AstraLive.Classify

open Finset

theorem Erdos413Barrier.odd_iff (n : ℕ) (ho : Odd n) :
    (∀ m : ℕ, m < n → m + m.primeFactors.card ≤ n) ↔
    n ∈ ({1, 3, 5, 9, 17, 33, 65, 129} : Finset ℕ) := by
  exact Erdos413Barrier.classify n ho
