import AstraLive.Bound

theorem TwoTapGrid.local_rank
    (p n m : ℕ) [Fact (Nat.Prime p)] (hn : 2 ≤ n)
    (D : ℤ) (unit : (D : ZMod p) ≠ 0)
    (a b : Fin m → ℤ) (u v : Fin m → Fin n → ℤ)
    (first : ∀ i j : Fin n,
      (∑ t : Fin m, a t * u t i * v t j) = if i = j then D else 0)
    (second : ∀ i j : Fin n,
      (∑ t : Fin m, b t * u t i * v t j) =
        if i.val = j.val + 1 then D else 0) :
    (p + 1) * n ≤ p * m + 1 := by
  apply PrivateRank.conclude hn (D : ZMod p) unit
    (fun t => (a t : ZMod p)) (fun t => (b t : ZMod p))
    (fun t i => (u t i : ZMod p)) (fun t i => (v t i : ZMod p))
  · intro i j
    simpa only [Int.cast_sum, Int.cast_mul, apply_ite (fun t : ℤ => (t : ZMod p)), Int.cast_zero]
      using congrArg (fun t : ℤ => (t : ZMod p)) (first i j)
  · intro i j
    simpa only [Int.cast_sum, Int.cast_mul, apply_ite (fun t : ℤ => (t : ZMod p)), Int.cast_zero]
      using congrArg (fun t : ℤ => (t : ZMod p)) (second i j)
