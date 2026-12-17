import AstraLive.Defs

open Finset
noncomputable section
namespace Subdiag

/-- The finite shift on orthogonal copies of a common support. -/
theorem chain_shift {R : Type*} [Ring R] [StarRing R] (n : ℕ) (p : R)
    (v : ℕ → R) (hp : ∀ i ≤ n, v i * p = v i)
    (ho : ∀ i ≤ n, ∀ j ≤ n, star (v i) * v j = if i = j then p else 0)
    (hn : v n ≠ 0) :
    let S := ∑ i ∈ range n, v (i + 1) * star (v i)
    S * star S * S = S ∧ (∀ i ≤ n, S ^ i * v 0 = v i) ∧
      S ^ n ≠ 0 ∧ S ^ (n + 1) = 0 := by
  intro S
  have step (i : ℕ) (hi : i < n) : S * v i = v (i + 1) := by
    dsimp [S]
    rw [sum_mul, sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [mul_assoc, ho i hi.le i hi.le, ite_eq_left rfl, hp (i + 1) hi]
    · intro j hj hji
      rw [mul_assoc, ho j (mem_range.mp hj).le i hi.le, ite_eq_right hji, mul_zero]
  have back (i : ℕ) (hi : i < n) : star S * v (i + 1) = v i := by
    dsimp [S]
    rw [star_sum, sum_mul, sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [star_mul, star_star, mul_assoc, ho (i + 1) hi (i + 1) hi, ite_eq_left rfl,
          hp i hi.le]
    · intro j hj hji
      rw [star_mul, star_star, mul_assoc, ho (j + 1) (mem_range.mp hj) (i + 1) hi,
          ite_eq_right (fun h => hji (Nat.succ.inj h)), mul_zero]
  have last : S * v n = 0 := by
    dsimp [S]
    rw [sum_mul]
    apply sum_eq_zero
    intro i hi
    have ht := mem_range.mp hi
    rw [mul_assoc, ho i ht.le n le_rfl, ite_eq_right ht.ne, mul_zero]
  have orbit (i : ℕ) (hi : i ≤ n) : S ^ i * v 0 = v i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, ih (Nat.le_of_succ_le hi), step i hi]
  refine ⟨?_, orbit, ?_, ?_⟩
  · change S * star S * (∑ i ∈ range n, v (i + 1) * star (v i)) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have ht := mem_range.mp hi
    rw [← mul_assoc, mul_assoc S (star S), back i ht, step i ht]
  · intro hz
    apply hn
    rw [← orbit n le_rfl, hz, zero_mul]
  · rw [pow_succ]
    change S ^ n * (∑ i ∈ range n, v (i + 1) * star (v i)) = 0
    rw [mul_sum]
    apply sum_eq_zero
    intro i hi
    have ht := mem_range.mp hi
    rw [← mul_assoc, ← orbit (i + 1) ht, ← mul_assoc, ← pow_add, Nat.add_comm n,
        pow_add, mul_assoc _ (S ^ n), orbit n le_rfl, pow_succ S i, mul_assoc _ S,
        last, mul_zero, zero_mul]

end Subdiag
