import AstraLive.Divisors
import Mathlib.Tactic.NormNum.Prime

/-! Direct divisor-sum checks of all five integers, including Wall's example. -/

namespace Unitary

private theorem verify (n : ℕ) (xs : List ℕ) (he : xs.prod = n)
    (hs : succs xs = 2*n) (hp : xs.Pairwise Nat.Coprime)
    (hc : ∀ x ∈ xs, Component x) : (unitary n).sum id = 2*n := by
  rw [← he, divisor_formula hp hc, he, hs]

private theorem component_of_prime {p : ℕ} (h : p.Prime) : Component p :=
  ⟨p, 1, h, by decide, pow_one p |>.symm⟩

theorem six : (unitary 6).sum id = 2*6 := by
  apply verify 6 [2,3] rfl rfl (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  constructor <;> apply component_of_prime <;> norm_num

theorem sixty : (unitary 60).sum id = 2*60 := by
  apply verify 60 [4,3,5] rfl rfl (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨⟨2, 2, Nat.prime_two, by decide, rfl⟩, ?_, ?_⟩ <;>
    apply component_of_prime <;> norm_num

theorem ninety : (unitary 90).sum id = 2*90 := by
  apply verify 90 [2,9,5] rfl rfl (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨?_, ⟨3, 2, by norm_num, by decide, rfl⟩, ?_⟩ <;>
    apply component_of_prime <;> norm_num

theorem fourth : (unitary 87360).sum id = 2*87360 := by
  apply verify 87360 [64,3,5,7,13] rfl rfl (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨⟨2, 6, Nat.prime_two, by decide, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
    apply component_of_prime <;> norm_num

theorem wall : (unitary 146361946186458562560000).sum id = 2*146361946186458562560000 := by
  apply verify _ [262144,3,625,7,11,13,19,37,79,109,157,313] rfl rfl (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨⟨2, 18, Nat.prime_two, by decide, rfl⟩, ?_, ⟨5, 4, by norm_num, by decide, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply component_of_prime <;> norm_num

theorem examples {n : ℕ} (h : Known n) :
    0 < n ∧ n ≤ limit ∧ (unitary n).sum id = 2*n := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, six⟩
  · exact ⟨by decide, by decide, sixty⟩
  · exact ⟨by decide, by decide, ninety⟩
  · exact ⟨by decide, by decide, fourth⟩
  · exact ⟨by decide, by decide, wall⟩

end Unitary
