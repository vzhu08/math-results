import AstraLive.Branch

namespace GamePeak

theorem forced_peak (r c : ℕ) (hc : 0 < c)
    (p : Verdict false (1 + 8^(r+1) * c)) :
    Requires (1 + 2 * 8^(r+1) * c) (1 + 24 * 9^r * c) (2 * (r+1)) := by
  intro cap d b t
  have t' : Tree (1 + 2 * 8^(r+1) * c) cap d b
      (1+16*(2^0*(8^r*c))) := by
    rw [show 1+16*(2^0*(8^r*c)) = 1+2*8^(r+1)*c by ring]
    exact t
  rw [show 1+8^(r+1)*c = 1+8*(8^r*c) by ring] at p
  rw [show 1+24*9^r*c = 1+24*(9^r*c) by ring]
  exact iterate r c 0 hc (by apply le_of_eq; ring) p t'

theorem lift_bound (r a k : ℕ) (ha : 0 < a) (hk : 9 ≤ k)
    (p : Verdict false (1+k*8^(r+1)*a)) :
    Requires (1+(2*k)*8^(r+1)*a) (1+24*9^(r+1)*a) (2*(r+1)) := by
  rw [show 1+k*8^(r+1)*a = 1+8^(r+1)*(k*a) by ring] at p
  rw [show 1+(2*k)*8^(r+1)*a = 1+2*8^(r+1)*(k*a) by ring,
      show 1+24*9^(r+1)*a = 1+24*9^r*(9*a) by ring]
  intro cap d b tr
  have h := forced_peak r (k*a) (Nat.mul_pos (by omega) ha) p tr
  exact ⟨Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right a hk)) _) h.1, h.2⟩

theorem four_roots (r a : ℕ) (ha : 0 < a) :
    ∃ u ∈ ({12, 18, 24, 36} : Set ℕ),
      Requires (1 + u * 8^(r+1) * a) (1 + 24 * 9^(r+1) * a) (2 * (r+1)) := by
  by_cases p : Verdict false (1+12*8^(r+1)*a)
  · exact ⟨24, by simp, lift_bound r a 12 ha (by decide) p⟩
  by_cases q : Verdict true (1+12*8^(r+1)*a)
  · have h := winning q
    rw [show 1+12*8^(r+1)*a = 1+8*(12*8^r*a) by ring, (jump _).1, (jump _).2,
        show 1+12*(12*8^r*a) = 1+18*8^(r+1)*a by ring,
        show 1+6*(12*8^r*a) = 1+9*8^(r+1)*a by ring] at h
    rcases h with h | h
    · exact ⟨36, by simp, lift_bound r a 18 ha (by decide) h⟩
    · exact ⟨18, by simp, lift_bound r a 9 ha (by decide) h⟩
  · refine ⟨12, by simp, ?_⟩
    intro cap d b tr
    cases b
    · exact False.elim (p tr.verdict)
    · exact False.elim (q tr.verdict)

end GamePeak
