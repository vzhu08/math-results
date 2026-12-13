import AstraLive.Weight

/-! Count only values above the small exceptional interval and outside the
multiples of 2^k. Such a value costs a definite amount of weight. -/

open Finset
namespace Spine.State

def eligible (k N m : ℕ) : Prop := m ≤ N ∧ 2^(19000*k) < m ∧ ¬2^k ∣ m

open Classical in
noncomputable def terminal (k N : ℕ) (s : State) : Finset ℕ :=
  {m ∈ {s.p.1} | eligible k N m}

variable {s : State} {k N : ℕ}

private theorem growth : (2 : ℚ) ≤ w^1000 := by
  have hb (n : ℕ) : 1 + (n:ℚ)/1000 ≤ w^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih w_pos.le)
      unfold w
      linarith [Nat.cast_nonneg (α := ℚ) n]
  exact le_trans (by norm_num : (2:ℚ) ≤ 1+(↑(1000:ℕ):ℚ)/1000) (hb 1000)

private theorem pay (hn : 19000*k ≤ s.n) (hb : s.b ≤ 2*k) :
    (2:ℚ)^k ≤ w^s.n*z^s.b := by
  have hw : 1 ≤ w := by norm_num [w]
  have hw' : (2:ℚ)^(19*k) ≤ w^s.n := by
    calc
      _ ≤ (w^1000)^(19*k) := pow_le_pow_left₀ (by norm_num) growth _
      _ = w^(19000*k) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ hw hn
  have hz : z^(2*k) ≤ z^s.b := pow_le_pow_of_le_one z_pos.le (by norm_num [z]) hb
  calc
    _ = (2:ℚ)^(19*k) * z^(2*k) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      norm_num [z]
    _ ≤ _ := mul_le_mul hw' hz (pow_nonneg z_pos.le _) (pow_nonneg w_pos.le _)

theorem terminal_bound (h : s.Sound) (k N : ℕ) :
    (2:ℚ)^k * (terminal k N s).card ≤ (22*N : ℚ)*s.mass := by
  classical
  by_cases hm : eligible k N s.p.1
  · have hb : s.b ≤ 2*k := by
      by_contra! hbad
      exact hm.2.2 (dvd_trans (pow_dvd_pow 2 (show k ≤ s.b / 2 by omega)) h.dt)
    have hn : 19000*k ≤ s.n := by
      by_contra! hsmall
      exact (not_lt_of_ge (h.cap.trans (Nat.pow_le_pow_right (by decide) hsmall.le))) hm.2.1
    have ht : (s.p.1 : ℚ) ≤ N := by exact_mod_cast hm.1
    have he : (s.p.2 : ℚ) ≤ s.p.1 := by exact_mod_cast h.le
    have hu : L s.p.1 s.p.2 ≤ 22*(N : ℚ) := by unfold L; linarith
    simp only [terminal, filter_singleton, ite_eq_left hm, card_singleton, Nat.cast_one, mul_one]
    refine (pay hn hb).trans ?_
    calc
      _ = L s.p.1 s.p.2 * s.mass := by
        unfold mass
        rw [mul_div_cancel₀ _ h.toValid.posL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hu s.mass_nonneg
  · simp only [terminal, filter_singleton, ite_eq_right hm, card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by positivity) s.mass_nonneg

end Spine.State
