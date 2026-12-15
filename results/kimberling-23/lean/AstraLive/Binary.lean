import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Kimberling

/-- Arc membership and bounded stages. z gives true fractional parts.
    Approximation bounds hold up to an integer number of turns.
    The cutoff includes specification j at stage m only for j ≤ m. -/
theorem bounded_test (x : ℝ) (x0 : 0 ≤ x) (z : ℕ → ℕ → ℝ)
    (M X R : ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ) (test : ℕ → ℕ → ℕ → Prop)
    (rangeZ : ∀ j i, 0 ≤ z j i ∧ z j i < 1)
    (size : ∀ m, 0 < M m)
    (bits : ∀ m, X m ≤ M m * x ∧ M m * x ≤ X m + 1)
    (approx : ∀ j i m, test j i m →
      0 ≤ v j i m ∧ v j i m < M m ∧
      ∃ k : ℤ, |v j i m - M m * z j i - M m * (k : ℝ)| ≤ R m)
    (fine : ∀ j i (ε : ℝ), 0 < ε → ∃ N, ∀ m ≥ N,
      test j i m ∧ 2 * R m + 1 < M m * ε) :
    (∃ j, ∀ i, z j i ≤ x) ↔
    (∃ b : ℕ, ∀ m : ℕ, ∃ j ≤ b, m < j ∨ ∀ i, test j i m →
      v j i m ≤ X m + R m + 1 ∨ M m - R m ≤ v j i m) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, fun m => ⟨j, le_rfl, Or.inr ?_⟩⟩
    intro i hi
    obtain ⟨_, _, k, hk⟩ := approx j i m hi
    obtain ⟨hl, hu⟩ := abs_le.mp hk
    rcases le_or_gt k 0 with h | h
    · left
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast h
      linarith only [hu, mul_nonpos_of_nonneg_of_nonpos (size m).le hk',
        mul_le_mul_of_nonneg_left (hj i) (size m).le, (bits m).2]
    · right
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith only [hl, mul_nonneg (size m).le (rangeZ j i).1,
        mul_le_mul_of_nonneg_left hk' (size m).le]
  · rintro ⟨b, hb⟩
    by_contra bad
    have fails (j : ℕ) : ∃ N, ∀ m ≥ N, ∃ i, test j i m ∧
        X m + R m + 1 < v j i m ∧ v j i m < M m - R m := by
      have h : ¬ ∀ i, z j i ≤ x := fun a => bad ⟨j, a⟩
      obtain ⟨i, hi⟩ := not_forall.mp h
      have pos : 0 < min (z j i - x) (1 - z j i) :=
        lt_min (sub_pos.mpr (lt_of_not_ge hi)) (sub_pos.mpr (rangeZ j i).2)
      obtain ⟨N, hN⟩ := fine j i _ pos
      refine ⟨N, ?_⟩
      intro m hm
      obtain ⟨ht, he⟩ := hN m hm
      obtain ⟨hv, hv', k, hk⟩ := approx j i m ht
      obtain ⟨hl, hu⟩ := abs_le.mp hk
      have gl := he.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (size m).le)
      have gr := he.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (size m).le)
      have hn := (abs_nonneg _).trans hk
      have kk : k = 0 := by
        rcases lt_trichotomy k 0 with h | h | h
        · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          linarith only [hu, gr, hv, hn, mul_le_mul_of_nonneg_left h' (size m).le]
        · exact h
        · have h' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          linarith only [hl, gl, hv', hn, mul_nonneg (size m).le x0,
            mul_le_mul_of_nonneg_left h' (size m).le]
      subst k
      simp only [Int.cast_zero, mul_zero, sub_zero] at hl hu
      exact ⟨i, ht, by linarith only [hl, gl, (bits m).1], by linarith only [hu, gr]⟩
    choose N hN using fails
    have bound (s : ℕ) : ∃ n, ∀ j ≤ s, N j ≤ n := by
      induction s with
      | zero =>
        refine ⟨N 0, ?_⟩
        intro j hj
        rw [show j = 0 by omega]
      | succ s ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨max n (N (s+1)), ?_⟩
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with h | h
        · rw [h]
          exact le_max_right _ _
        · exact (hn j (by omega)).trans (le_max_left _ _)
    obtain ⟨n, hn⟩ := bound b
    obtain ⟨j, hj, pass⟩ := hb (max b n)
    obtain ⟨i, hi, h1, h2⟩ := hN j (max b n) ((hn j hj).trans (le_max_right _ _))
    rcases pass with h | h
    · exact (not_lt_of_ge (hj.trans (le_max_left _ n))) h
    exact (h i hi).elim (not_le_of_gt h1) (not_le_of_gt h2)

end Kimberling
