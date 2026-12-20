import AstraLive.Residual

/-! Bounds used when all remaining components exceed a fixed threshold. -/

namespace Unitary

theorem two_budget {m u b l : ℕ} {xs : List ℕ} (h : Rest m u b l xs) :
    2 ^ xs.length ∣ u := by
  have ho := h.odd
  have hodd : Nat.Coprime 2 xs.prod := cop_prod fun x hx =>
    Nat.prime_two.coprime_iff_not_dvd.mpr (by have := ho x hx; omega)
  apply (hodd.pow_left xs.length).dvd_of_dvd_mul_right
  rw [h.balance]
  apply dvd_mul_of_dvd_right
  clear h hodd
  induction xs with
  | nil => simp
  | cons c cs ih =>
    have hh := ho c (by simp)
    rw [List.length_cons, pow_succ', succs_cons]
    exact Nat.mul_dvd_mul (by omega : 2 ∣ c+1) (ih fun x hx => ho x (by simp [hx]))

theorem exchange {x y c d D S : ℕ} (hd : 0 < d) (hcd : c ≤ d)
    (h : y * (c+1) * S < x * c * D) : y * ((d+1) * S) < x * (d * D) := by
  suffices y * ((d+1) * S) * c < x * (d * D) * c from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = y * S * (c * (d+1)) := by ring
    _ ≤ y * S * (d * (c+1)) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_succ, Nat.mul_succ, mul_comm c d]
      omega
    _ = y * (c+1) * S * d := by ring
    _ < x * c * D * d := Nat.mul_lt_mul_of_pos_right h hd
    _ = _ := by ring

theorem ratio_tail {x y t : ℕ} (r : ℕ) (xs : List ℕ) (lt : y * (t+1)^r < x * t^r)
    (hl : ∀ c ∈ xs, t ≤ c) (hn : xs.length ≤ r) : y * succs xs < x * xs.prod := by
  induction r generalizing x y xs with
  | zero =>
    have := List.length_eq_zero_iff.mp (show xs.length = 0 by omega)
    subst xs
    simpa using lt
  | succ r ih =>
    cases xs with
    | nil =>
      simp only [succs_nil, List.prod_nil, mul_one]
      by_contra! he
      exact (not_lt_of_ge (Nat.mul_le_mul he
        (Nat.pow_le_pow_left (Nat.le_succ _) _))) lt
    | cons c cs =>
      rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc] at lt
      have hs := ih cs lt (fun d hd => hl d (by simp [hd])) (by simpa using hn)
      rw [succs_cons, List.prod_cons]
      have hp : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at lt)
      have hc := hl c (by simp)
      exact exchange (hp.trans_le hc) hc hs

def terminal (z s x y t k : ℕ) : Bool :=
  !(x*t^k).ble (y*(t+1)^k) &&
  (!(z*t^(k+1)).ble limit || !(s % 2^(k+1)).beq 0)

theorem terminal_sound {z s x y t k : ℕ} (ok : terminal z s x y t k = true) :
    y < x ∧ ∀ xs : List ℕ, (∀ c ∈ xs, t ≤ c) → z * xs.prod ≤ limit →
      2 ^ xs.length ∣ s → y * succs xs < x * xs.prod := by
  obtain ⟨hlt, hcap⟩ := Bool.and_eq_true_iff.mp ok
  have lt : y * (t+1)^k < x * t^k := by
    by_contra! h
    simp [show (x*t^k).ble (y*(t+1)^k) = true from Nat.ble_eq.mpr h] at hlt
  constructor
  · simpa using ratio_tail k [] lt (by simp) (by simp)
  intro xs hl hz hs
  apply ratio_tail k xs lt hl
  by_contra! hn
  have hd : 2^(k+1) ∣ s := (pow_dvd_pow 2 hn).trans hs
  have ht : 0 < t := by
    by_contra! hh
    have hm : (z*t^(k+1)).ble limit = true := by simp [show t = 0 by omega]
    simp [hm, Nat.mod_eq_zero_of_dvd hd] at hcap
  have hpow : t^xs.length ≤ xs.prod := by
    clear hz hs hd hn
    induction xs with
    | nil => simp
    | cons c cs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl c (by simp)) (ih fun x hx => hl x (by simp [hx]))
  have hle := (Nat.mul_le_mul_left z ((Nat.pow_le_pow_right ht hn).trans hpow)).trans hz
  have hm : (z*t^(k+1)).ble limit = true := Nat.ble_eq.mpr hle
  simp [hm, Nat.mod_eq_zero_of_dvd hd] at hcap

end Unitary
