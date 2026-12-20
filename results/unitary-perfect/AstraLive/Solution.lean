import AstraLive.AllCases
import AstraLive.Examples

namespace Unitary

/-- All positive integers through the inclusive endpoint, using all unitary divisors. -/
theorem through100 (n : ℕ) :
    (0 < n ∧ n ≤ 10 ^ 100 ∧
      (n.divisors.filter fun d => Nat.Coprime d (n / d)).sum id = 2 * n) ↔
      (n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 ∨ n = 146361946186458562560000) := by
  constructor
  · rintro ⟨hn, hs, he⟩
    exact reduction allCases hn hs he
  · exact examples

/-- An unrestricted lower bound for every other unitary perfect number. -/
theorem sixth_gt (n : ℕ) (hp : 0 < n)
    (h : (n.divisors.filter fun d => Nat.Coprime d (n / d)).sum id = 2 * n)
    (h₁ : n ≠ 6) (h₂ : n ≠ 60) (h₃ : n ≠ 90) (h₄ : n ≠ 87360)
    (h₅ : n ≠ 146361946186458562560000) : 10 ^ 100 < n := by
  by_contra! hs
  exact ((through100 n).mp ⟨hp, hs, h⟩).elim h₁
    (fun e => e.elim h₂ (fun f => f.elim h₃ (fun g => g.elim h₄ h₅)))

/-- Equivalent formulation with only the proper unitary divisors. -/
theorem proper_through100 (n : ℕ) :
    (0 < n ∧ n ≤ 10 ^ 100 ∧
      ((Finset.Ico 1 n).filter fun d => d ∣ n ∧ Nat.Coprime d (n / d)).sum id = n) ↔
      (n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 ∨ n = 146361946186458562560000) := by
  rw [← through100]
  by_cases hp : 0 < n
  · have hn : n ∈ unitary n := (mem_unitary hp).mpr ⟨1, by simp⟩
    have hs : (Finset.Ico 1 n).filter (fun d => d ∣ n ∧ Nat.Coprime d (n / d)) =
        (unitary n).erase n := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase, unitary, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hl⟩, hd, hc⟩
        exact ⟨hl.ne, ⟨hd, hp.ne'⟩, hc⟩
      · rintro ⟨hne, ⟨hd, _⟩, hc⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hp, lt_of_le_of_ne (Nat.le_of_dvd hp hd) hne⟩, hd, hc⟩
    have he := Finset.add_sum_erase (unitary n) id hn
    rw [hs]
    change n + ((unitary n).erase n).sum id = (unitary n).sum id at he
    unfold unitary at *
    omega
  · simp [hp]

end Unitary
