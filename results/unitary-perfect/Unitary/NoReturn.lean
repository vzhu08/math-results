module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Unitary

/-- A path of `m` prime-to-prime moves of the form `x ↦ d*x - 1`, with `2 ≤ d`. -/
inductive PrimePath (q : ℕ) : ℕ → ℕ → Prop where
  | nil (hq : q.Prime) : PrimePath q 0 q
  | step {m x : ℕ} (path : PrimePath q m x) (d : ℕ) (hd : 2 ≤ d)
      (hp : (d * x - 1).Prime) : PrimePath q (m + 1) (d * x - 1)

namespace PrimePath

theorem start_prime {q r m : ℕ} (path : PrimePath q m r) : q.Prime := by
  induction path with
  | nil hq => exact hq
  | step _ _ _ _ ih => exact ih

theorem end_prime {q r m : ℕ} (path : PrimePath q m r) : r.Prime := by
  cases path with
  | nil hq => exact hq
  | step _ _ _ hp => exact hp

/-- The affine representation remembers the least possible gap `A - B`.
Equality forces each multiplier to be two. -/
private theorem affine {q r m : ℕ} (path : PrimePath q m r) :
    ∃ A B : ℕ, B < A ∧ (0 < m → 0 < B) ∧ r + B = A * q ∧
      (B + 1 = A → A = 2 ^ m ∧ (0 < m → (2 * q - 1).Prime)) := by
  induction path with
  | nil hq =>
      refine ⟨1, 0, by decide, ?_, by simp, ?_⟩
      · omega
      · refine fun _ => ⟨by simp, ?_⟩
        omega
  | @step m x path d hd hp ih =>
      obtain ⟨A, B, hgap, _, hx, hf⟩ := ih
      have hdpos : 0 < d := by omega
      have hprod := Nat.mul_pos hdpos path.end_prime.pos
      have hle := Nat.mul_le_mul_left d (show B + 1 ≤ A by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      refine ⟨d * A, d * B + 1, by omega, fun _ => by omega, ?_, ?_⟩
      · calc
          (d * x - 1) + (d * B + 1) = d * x + d * B := by omega
          _ = d * (x + B) := (Nat.mul_add ..).symm
          _ = (d * A) * q := by rw [hx, Nat.mul_assoc]
      · intro hmin
        have htwo : d = 2 := by omega
        have heq : B + 1 = A := Nat.eq_of_mul_eq_mul_left hdpos (by
          rw [Nat.mul_add, Nat.mul_one]
          omega)
        obtain ⟨hA, hfirst⟩ := hf heq
        refine ⟨?_, ?_⟩
        · rw [htwo, hA, pow_succ, Nat.mul_comm]
        · intro _
          by_cases hm : m = 0
          · have hone : A = 1 := by simpa [hm] using hA
            rw [hone, Nat.one_mul] at hx
            have hxq : x = q := by omega
            simpa only [htwo, hxq] using hp
          · exact hfirst (Nat.pos_of_ne_zero hm)

end PrimePath

private theorem forced_affine {q r A B : ℕ} (hq : 1 < q) (hodd : Odd q)
    (hgap : B < A) (hr : r + B = A * q) (hdiv : r ∣ (q ^ 2 + 1) / 2) :
    2 * A = q + 1 ∧ B + 1 = A ∧ r = (q ^ 2 + 1) / 2 := by
  obtain ⟨u, hu⟩ := hodd
  have hEven : 2 ∣ q ^ 2 + 1 := ⟨2 * u ^ 2 + 2 * u + 1, by rw [hu]; ring⟩
  have hdouble : 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 := Nat.mul_div_cancel' hEven
  have hrdiv : r ∣ q ^ 2 + 1 := hdouble ▸ dvd_mul_of_dvd_right hdiv 2
  have hrle : r ≤ (q ^ 2 + 1) / 2 := Nat.le_of_dvd (by omega) hdiv
  have hqsplit : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
  have hAsplit : A - 1 + 1 = A := Nat.sub_add_cancel (by omega)
  have hqmul : A * q = A * (q - 1) + A := by
    calc
      A * q = A * ((q - 1) + 1) := congrArg (A * ·) hqsplit.symm
      _ = A * (q - 1) + A := by ring
  have hqnorm : (q + 1) * (q - 1) + 2 = q ^ 2 + 1 := by
    simpa only [hqsplit] using (show (q - 1 + 1 + 1) * (q - 1) + 2 = (q - 1 + 1) ^ 2 + 1 by ring)
  have hrlow : A * (q - 1) + 1 ≤ r := by omega
  have hbound : 2 * A ≤ q + 1 := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_right h (show 0 < q - 1 by omega)
    have htwor := (Nat.mul_le_mul_left 2 hrle).trans_eq hdouble
    have hmono := Nat.mul_le_mul_left 2 hrlow
    have hexpand : 2 * (A * (q - 1) + 1) = (2 * A) * (q - 1) + 2 := by ring
    omega
  have hsumdiv : r ∣ A ^ 2 + B ^ 2 := by
    have heq : A ^ 2 * (q ^ 2 + 1) = r * (r + 2 * B) + (A ^ 2 + B ^ 2) := by
      calc
        A ^ 2 * (q ^ 2 + 1) = (A * q) ^ 2 + A ^ 2 := by ring
        _ = _ := by rw [← hr]; ring
    have hmul : r ∣ A ^ 2 * (q ^ 2 + 1) := dvd_mul_of_dvd_right hrdiv _
    rw [heq] at hmul
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right r (r + 2 * B))).mpr hmul
  have hApos : 0 < A := by omega
  have hsumpos : 0 < A ^ 2 + B ^ 2 := Nat.add_pos_left (Nat.pow_pos hApos) _
  have hle := Nat.le_of_dvd hsumpos hsumdiv
  have hBsq : B ^ 2 ≤ (A - 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have hAsq : A ^ 2 + (A - 1) ^ 2 = A * (2 * (A - 1)) + 1 := by
    simpa only [hAsplit] using
      (show (A - 1 + 1) ^ 2 + (A - 1) ^ 2 = (A - 1 + 1) * (2 * (A - 1)) + 1 by ring)
  have hmul := Nat.mul_le_mul_left A (show 2 * (A - 1) ≤ q - 1 by omega)
  have heqprod : A * (2 * (A - 1)) = A * (q - 1) := by omega
  have heqA : 2 * A = q + 1 := by
    have := Nat.eq_of_mul_eq_mul_left hApos heqprod
    omega
  have heqR : r = A * (q - 1) + 1 := by omega
  have hmul_eq : 2 * (A * (q - 1)) = (q + 1) * (q - 1) := by
    rw [← heqA, Nat.mul_assoc]
  exact ⟨heqA, by omega, by omega⟩

/-- Proper factors of the Mersenne candidates in the exponent range, except exponent 31. -/
private def mersenneFactor : ℕ → ℕ
  | 27 | 33 | 39 | 45 => 7
  | 29 => 233
  | 35 => 31
  | 37 => 223
  | 41 => 13367
  | 43 => 431
  | 47 => 2351
  | 49 => 127
  | _ => 3

private theorem not_prime_of_factor {c n : ℕ} (hc : 1 < c) (hcn : c < n) (hdvd : c ∣ n) :
    ¬n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd c hdvd with h | h <;> omega

set_option maxRecDepth 4096 in
private theorem mersenne_obstruction {s : ℕ} (hlo : 27 ≤ s) (hhi : s ≤ 49)
    (hp : (2 ^ s - 1).Prime) (hp' : (2 * (2 ^ s - 1) - 1).Prime) : False := by
  by_cases hs : s = 31
  · subst s
    exact not_prime_of_factor (c := 9241) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hp'
  · have hfactor :
        1 < mersenneFactor s ∧ mersenneFactor s < 2 ^ s - 1 ∧ mersenneFactor s ∣ 2 ^ s - 1 := by
      clear hp hp'
      interval_cases s <;> first | exact (hs rfl).elim | decide +kernel
    exact not_prime_of_factor hfactor.1 hfactor.2.1 hfactor.2.2 hp

/-- A nonempty prime path from `q` in this range cannot end at a divisor of `(q²+1)/2`. -/
theorem no_return {q r m : ℕ} (hlo : 10 ^ 8 < q) (hhi : q < 10 ^ 15)
    (hdiv : r ∣ (q ^ 2 + 1) / 2) (hm : 0 < m) (path : PrimePath q m r) : False := by
  have hq := path.start_prime
  have hodd := hq.odd_of_ne_two (by omega)
  obtain ⟨A, B, hgap, _, hr, hf⟩ := path.affine
  obtain ⟨hA, hB, _⟩ := forced_affine hq.one_lt hodd hgap hr hdiv
  obtain ⟨hpowA, hfirst⟩ := hf hB
  have hpow : 2 ^ (m + 1) = q + 1 := by
    rw [pow_succ, ← hpowA, Nat.mul_comm, hA]
  have hqeq : q = 2 ^ (m + 1) - 1 := by omega
  have hmin : 27 ≤ m + 1 := by
    by_contra! h
    have hs := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show m + 1 ≤ 26 by omega)
    norm_num at hs
    omega
  have hmax : m + 1 ≤ 49 := by
    by_contra! h
    have hs := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 50 ≤ m + 1 by omega)
    norm_num at hs
    omega
  exact mersenne_obstruction hmin hmax (hqeq ▸ hq) (hqeq ▸ hfirst hm)

end Unitary
