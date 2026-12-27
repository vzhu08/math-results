import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos889Sharp

private theorem at330 (k : ℕ) (hk : 1 ≤ k) :
    ((330 + k).primeFactors.filter (fun p => k < p)).card ≤ 1 := by
  by_cases hs : k < 18
  · have h : ∀ i : Fin 18, 1 ≤ i.val →
        ((330 + i.val).primeFactors.filter (fun p => i.val < p)).card ≤ 1 := by
      decide +kernel
    exact h ⟨k, hs⟩ hk
  refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
  obtain ⟨hp, hkp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hkq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  by_contra hne
  have h := ((Nat.coprime_primes hpp hqp).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd
  have hprod := Nat.le_of_dvd (by omega : 0 < 330 + k) h
  have hb := Nat.mul_le_mul (show k + 1 ≤ p from hkp) (show 19 ≤ q by omega)
  omega

private theorem coprod {p : ℕ} (s : Finset ℕ)
    (hs : ∀ q ∈ s, p.Coprime q) : p.Coprime (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    exact (hs q (Finset.mem_insert_self _ _)).mul_right
      (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))

private theorem prod_dvd {n : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hprime, hdiv⟩ := hs p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ s, Nat.Prime q ∧ q ∣ n :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      apply coprod
      intro q hq
      exact (Nat.coprime_primes hprime (hsub q hq).1).mpr (by rintro rfl; exact hp hq)
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd hdiv (ih hsub)

/-- The least prime missing from n lies in the interval used by the certificate. -/
private theorem missing {n C : ℕ} (hn : 0 < n) (hd : 210 ∣ n)
    (hprod : n < ∏ q ∈ (Finset.range (C + 1)).filter Nat.Prime, q) :
    ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ≤ C ∧ ¬ p ∣ n ∧
      ∀ q : ℕ, q.Prime → q < p → q ∣ n := by
  have hex : ∃ p : ℕ, p.Prime ∧ p ≤ C ∧ ¬ p ∣ n := by
    by_contra hbad
    apply (Nat.not_le.mpr hprod)
    apply Nat.le_of_dvd hn
    apply prod_dvd
    intro p hp
    obtain ⟨hr, hpp⟩ := Finset.mem_filter.mp hp
    exact ⟨hpp, by
      by_contra hnd
      exact hbad ⟨p, hpp, Nat.le_of_lt_succ (Finset.mem_range.mp hr), hnd⟩⟩
  obtain ⟨hpp, hpc, hpn⟩ := Nat.find_spec hex
  have h11 : 11 ≤ Nat.find hex := by
    by_contra! hlt
    have h : ∀ q : Fin 11, Nat.Prime q.val → q.val ∣ 210 := by decide +kernel
    exact hpn (dvd_trans (h ⟨_, hlt⟩ hpp) hd)
  refine ⟨Nat.find hex, hpp, h11, hpc, hpn, ?_⟩
  intro q hq hlt
  by_contra hnd
  exact Nat.find_min hex hlt ⟨hq, hlt.le.trans hpc, hnd⟩

private theorem first_hit {n p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ p ∣ n + k := by
  have hr := Nat.mod_lt n hp.pos
  have hne : n % p ≠ 0 := fun he => hpn (Nat.dvd_iff_mod_eq_zero.mpr he)
  refine ⟨p - n % p, by omega, by omega, n / p + 1, ?_⟩
  rw [Nat.mul_succ]
  have := Nat.div_add_mod n p
  omega

/-- At the first hit, the only prime divisor above k is p. All the lower
prime divisors of n + k coincide with those of k. -/
private theorem support {n p k : ℕ} (hp : p.Prime)
    (hprev : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hk : 1 ≤ k) (hkp : k < p) (hd : p ∣ n + k)
    (h : ((n + k).primeFactors.filter (fun r => k < r)).card ≤ 1) :
    (n + k).primeFactors = insert p k.primeFactors := by
  have hn : n + k ≠ 0 := by omega
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  ext q
  rw [Finset.mem_insert]
  constructor
  · intro hq
    by_cases hlt : k < q
    · exact Or.inl (Finset.card_le_one.mp h _ (Finset.mem_filter.mpr ⟨hq, hlt⟩)
        _ (Finset.mem_filter.mpr ⟨hpm, hkp⟩))
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqn := hprev q hqp (by omega)
    exact Or.inr (Nat.mem_primeFactors.mpr
      ⟨hqp, (Nat.dvd_add_iff_right hqn).mpr hqd, by omega⟩)
  · rintro (rfl | hq)
    · exact hpm
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqn := hprev q hqp ((Nat.le_of_dvd hk hqd).trans_lt hkp)
    exact Nat.mem_primeFactors.mpr ⟨hqp, Nat.dvd_add hqn hqd, hn⟩

private theorem bound (B C : ℕ)
    (prior : ∀ n : ℕ, 330 < n →
      (∀ k : ℕ, 1 ≤ k → ((n + k).primeFactors.filter (fun p => k < p)).card ≤ 1) →
      210 ∣ n ∧ n < B)
    (primorial : B ≤
      ∏ q ∈ (Finset.range (C + 1)).filter Nat.Prime, q)
    (certificate : ∀ n p k : ℕ, 0 < n → n < B →
      p.Prime → 11 ≤ p → p ≤ C → ¬ p ∣ n →
      (∀ q : ℕ, q.Prime → q < p → q ∣ n) →
      1 ≤ k → k < p → p ∣ n + k →
      (n + k).primeFactors = insert p k.primeFactors →
      ∃ j : ℕ, 1 ≤ j ∧ (j ≤ 5040 ∨ j = 2 * k) ∧
        1 < ((n + j).primeFactors.filter (fun r => j < r)).card) :
    (∀ k : ℕ, 1 ≤ k → ((330 + k).primeFactors.filter (fun p => k < p)).card ≤ 1) ∧
    (∀ n : ℕ, 330 < n → ∃ k : ℕ, 1 ≤ k ∧
      1 < ((n + k).primeFactors.filter (fun p => k < p)).card) := by
  refine ⟨at330, ?_⟩
  intro n hn
  by_contra hnone
  have hgood (k : ℕ) (hk : 1 ≤ k) :
      ((n + k).primeFactors.filter (fun p => k < p)).card ≤ 1 :=
    le_of_not_gt fun h => hnone ⟨k, hk, h⟩
  obtain ⟨hd, hb⟩ := prior n hn hgood
  have hn' : 0 < n := by omega
  obtain ⟨p, hp, h11, hc, hpn, hprev⟩ := missing hn' hd (hb.trans_le primorial)
  obtain ⟨k, hk, hkp, hhit⟩ := first_hit hp hpn
  have hs := support hp hprev hk hkp hhit (hgood k hk)
  obtain ⟨j, hj, _, hbad⟩ := certificate n p k hn' hb hp h11 hc hpn hprev hk hkp hhit hs
  exact hnone ⟨j, hj, hbad⟩

end Erdos889Sharp

theorem Erdos889Sharp.sharpBound
    (prior : ∀ n : ℕ, 330 < n →
      (∀ k : ℕ, 1 ≤ k → ((n + k).primeFactors.filter (fun p => k < p)).card ≤ 1) →
      210 ∣ n ∧ n < 2 ^ (2 ^ 21 : ℕ))
    (primorial : (2 : ℕ) ^ (2 ^ 21 : ℕ) ≤
      ∏ q ∈ (Finset.range 1500001).filter Nat.Prime, q)
    (certificate : ∀ n p k : ℕ, 0 < n → n < 2 ^ (2 ^ 21 : ℕ) →
      p.Prime → 11 ≤ p → p ≤ 1500000 → ¬ p ∣ n →
      (∀ q : ℕ, q.Prime → q < p → q ∣ n) →
      1 ≤ k → k < p → p ∣ n + k →
      (n + k).primeFactors = insert p k.primeFactors →
      ∃ j : ℕ, 1 ≤ j ∧ (j ≤ 5040 ∨ j = 2 * k) ∧
        1 < ((n + j).primeFactors.filter (fun r => j < r)).card) :
    (∀ k : ℕ, 1 ≤ k → ((330 + k).primeFactors.filter (fun p => k < p)).card ≤ 1) ∧
    (∀ n : ℕ, 330 < n → ∃ k : ℕ, 1 ≤ k ∧
      1 < ((n + k).primeFactors.filter (fun p => k < p)).card) := by
  exact Erdos889Sharp.bound (2 ^ (2 ^ 21 : ℕ)) 1500000 prior primorial certificate
