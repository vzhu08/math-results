import AstraLive.Step
import AstraLive.Primes

/-! A split on one certified prime divisor of the reduced denominator.
The fuel is proposed by the search. The final lcm test checks it was sufficient. -/

namespace Unitary

theorem some_power {p : ℕ} {xs : List ℕ} (hp : p.Prime)
    (hc : ∀ x ∈ xs, Component x) (hd : p ∣ xs.prod) :
    ∃ i : ℕ, p * p^i ∈ xs := by
  induction xs with
  | nil => exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hx | hs
    · obtain ⟨q, e, hq, he, rfl⟩ := hc x (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hx)
      subst q
      cases e with
      | zero => omega
      | succ i => exact ⟨i, by simp [pow_succ']⟩
    · obtain ⟨i, hi⟩ := ih (fun y hy => hc y (by simp [hy])) hs
      exact ⟨i, List.mem_cons_of_mem x hi⟩

def viable (m u b l c : ℕ) : Bool :=
  l.ble c && (m*c*denom u b c).ble limit && (Nat.gcd (m*c) (denom u b c)).beq 1

theorem Rest.viable {m u b l c : ℕ} {xs : List ℕ} (h : Rest m u b l (c::xs)) :
    Unitary.viable m u b l c = true := by
  have hs := h.take (t := l) (fun x hx => h.floor x (List.mem_cons_of_mem _ hx))
  simp only [Unitary.viable, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  exact ⟨⟨h.floor c (by simp), hs.budget⟩, hs.disjoint.gcd_eq_one⟩

def powers (p m u b l : ℕ) : ℕ → ℕ → List Rule → Bool
  | 0, c, _ => !(m * Nat.lcm b c).ble limit
  | k+1, c, rs =>
    if viable m u b l c then
      match rs with
      | [] => false
      | r :: tail =>
        r.run (m*c) (numer u b c) (denom u b c) l && powers p m u b l k (c*p) tail
    else powers p m u b l k (c*p) rs

theorem powers_sound {p m u b l : ℕ} (k c : ℕ) (rs : List Rule)
    (ok : powers p m u b l k c rs = true) (i : ℕ) (xs : List ℕ)
    (h : Rest m u b l (c * p^i :: xs)) : Known (m * (c * p^i :: xs).prod) := by
  induction k generalizing c i rs with
  | zero =>
    have hdiv : c ∣ (c * p^i :: xs).prod := by
      rw [List.prod_cons, mul_assoc]
      exact dvd_mul_right _ _
    have hle := (Nat.mul_le_mul_left m
      (Nat.le_of_dvd h.pos (Nat.lcm_dvd h.divides hdiv))).trans h.size
    have ht : (m * Nat.lcm b c).ble limit = true := Nat.ble_eq.mpr hle
    simp [powers, ht] at ok
  | succ k ih =>
    rw [powers.eq_def] at ok
    dsimp only at ok
    cases i with
    | zero =>
      simp only [pow_zero, mul_one] at h ⊢
      rw [ite_eq_left h.viable] at ok
      cases rs with
      | nil => contradiction
      | cons r rs =>
        have h' := h.take (t := l) (fun x hx => h.floor x (List.mem_cons_of_mem _ hx))
        rw [List.prod_cons, ← mul_assoc]
        exact r.sound (Bool.and_eq_true_iff.mp ok).1 _ h'
    | succ i =>
      rw [pow_succ', ← mul_assoc] at h ⊢
      split at ok
      · cases rs with
        | nil => contradiction
        | cons r rs => exact ih _ rs (Bool.and_eq_true_iff.mp ok).2 i h
      · exact ih _ rs ok i h

def demand (q : Prime) (k : ℕ) (rs : List Rule) : Rule where
  run m u b l := (b % q.val).beq 0 &&
    powers q.val m u b (floorAt u b l) k q.val rs
  sound := by
    intro m u b l ok xs h
    obtain ⟨hd, hp⟩ := Bool.and_eq_true_iff.mp ok
    have hq : q.val ∣ b := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hd)
    obtain ⟨i, hi⟩ := some_power q.isPrime h.comp (hq.trans h.divides)
    have e := List.perm_cons_erase hi
    rw [e.prod_eq]
    exact powers_sound k _ rs hp i _ (h.perm e).adjust

end Unitary
