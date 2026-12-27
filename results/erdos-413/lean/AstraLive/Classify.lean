import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

open Finset
namespace Erdos413Barrier

private lemma positive_card {n : ℕ} (hn : 1 < n) : 0 < n.primeFactors.card := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact card_pos.mpr ⟨p,hp.mem_primeFactors hpn (by omega)⟩

private lemma single_prime {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hc : n.primeFactors.card ≤ 1) : ∃ a : ℕ, n = p^a := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  refine ⟨n.factorization p,(Nat.prod_primeFactors_pow_factorization hn).trans ?_⟩
  rw [prod_eq_single_of_mem p hp]
  intro q hq hne
  exact (hne (card_le_one.mp hc q hq p hp)).elim

private lemma check_list : ∀ n ∈ ({1, 3, 5, 9, 17, 33, 65, 129} : Finset ℕ),
    ∀ m ∈ range n, m + m.primeFactors.card ≤ n := by
  decide +kernel

private lemma diff_sq {x : ℕ} : (x-1)*(x+1) = x^2-1 := by
  rw [Nat.sub_mul,one_mul,sq,mul_add,mul_one]
  omega

private lemma mod_three_pow (v : ℕ) :
    (3^v % 8 = 1 ∧ v % 2 = 0) ∨ (3^v % 8 = 3 ∧ v % 2 = 1) := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h] <;> norm_num <;> omega

private lemma four_dvd {m a : ℕ} (hd : a ∣ 2^m) (ha : 3 ≤ a) : 4 ∣ a := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have h : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> contradiction
  exact Nat.pow_dvd_pow 2 h

/-- If 2^m + 1 were a power of three, its exponent would be even.
The two resulting divisors of 2^m cannot both be multiples of four. -/
private lemma plus_not_three (m v : ℕ) (hm : 4 ≤ m) : 2^m + 1 ≠ 3^v := by
  intro he
  have h16 : 16 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h8 : 8 ∣ 2^m := Nat.pow_dvd_pow 2 (by omega : 3 ≤ m)
  have hev : v % 2 = 0 := by
    have := mod_three_pow v
    omega
  rw [show v = (v/2)*2 by omega,pow_mul] at he
  have hgt : 4 ≤ 3^(v/2) := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show 3^(v/2) ≤ 3 by omega) 2
    omega
  have hprod : (3^(v/2)-1)*(3^(v/2)+1) = 2^m := by
    rw [diff_sq,← he]
    omega
  have hd : 3^(v/2)-1 ∣ 2^m := hprod ▸ Nat.dvd_mul_right _ _
  have hd' : 3^(v/2)+1 ∣ 2^m := hprod ▸ Nat.dvd_mul_left _ _
  have h₁ := four_dvd hd (by omega)
  have h₂ := four_dvd hd' (by omega)
  omega

private lemma disjoint_adjacent (x : ℕ) (hx : 16 ≤ x) (he : 8 ∣ x) :
    Disjoint (x-1).primeFactors (x+1).primeFactors := by
  apply disjoint_left.mpr
  intro p hl hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hl
  have hd' := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hr) hd
  rw [show x+1-(x-1) = 2 by omega] at hd'
  have heq := ((Nat.dvd_prime Nat.prime_two).mp hd').resolve_left hp.ne_one
  subst p
  omega

private lemma three_factors (m : ℕ) (hm : 4 ≤ m) :
    3 ≤ ((2^m)^2 - 1).primeFactors.card := by
  have h16 : 16 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h8 : 8 ∣ 2^m := Nat.pow_dvd_pow 2 (by omega : 3 ≤ m)
  have h3 : ¬3 ∣ 2^m := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hl : 1 < 2^m-1 := by omega
  have hr : 1 < 2^m+1 := by omega
  rw [← diff_sq,Nat.primeFactors_mul (by omega) (by omega),
    card_union_of_disjoint (disjoint_adjacent _ h16 h8)]
  have ha := positive_card hl
  have hb := positive_card hr
  by_contra! h
  have hdiv : 3 ∣ 2^m-1 ∨ 3 ∣ 2^m+1 := by
    have he := Nat.mod_add_div (2^m) 3
    have he' := Nat.mod_lt (2^m) (by decide : 0 < 3)
    rcases (show 2^m % 3 = 0 ∨ 2^m % 3 = 1 ∨ 2^m % 3 = 2 by omega) with h0 | h1 | h2
    · exact (h3 (Nat.dvd_of_mod_eq_zero h0)).elim
    · exact .inl ⟨2^m/3,by omega⟩
    · exact .inr ⟨2^m/3+1,by omega⟩
  rcases hdiv with hdiv | hdiv
  · obtain ⟨v,hv⟩ := single_prime (Nat.prime_three.mem_primeFactors hdiv (by omega)) (by omega)
    have := mod_three_pow v
    omega
  · obtain ⟨v,hv⟩ := single_prime (Nat.prime_three.mem_primeFactors hdiv (by omega)) (by omega)
    exact plus_not_three m v hm hv

/-- Gaps two and three detect the same three odd prime factors,
according to the parity of the exponent. -/
private lemma exponent_lt (a : ℕ) (h : ∀ m : ℕ, m < 2^a+1 → m + m.primeFactors.card ≤ 2^a+1) :
    a < 8 := by
  by_contra! he
  let m := a/2
  have hm : 4 ≤ m := by unfold m; omega
  have hcard := three_factors m hm
  have hx : 1 < (2^m)^2 := by
    rw [← pow_mul]
    exact Nat.one_lt_pow (by omega) (by decide)
  have hcases : a = m*2 ∨ a = m*2+1 := by unfold m; omega
  rcases hcases with ha | ha
  · rw [ha,pow_mul] at h
    have := h ((2^m)^2-1) (by omega)
    omega
  · rw [ha,pow_succ,pow_mul] at h
    have hd : 2 ∣ (2^m)^2 := by
      rw [← pow_mul]
      exact Nat.pow_dvd_pow 2 (by omega : 1 ≤ m*2)
    have hout : 2 ∉ ((2^m)^2-1).primeFactors := by
      intro hmem
      have := Nat.dvd_of_mem_primeFactors hmem
      omega
    have hh := h (2*((2^m)^2-1)) (by omega)
    rw [Nat.primeFactors_mul (by decide) (by omega),Nat.prime_two.primeFactors,
      singleton_union,card_insert_of_notMem hout] at hh
    omega

end Erdos413Barrier

open Erdos413Barrier in
theorem Erdos413Barrier.classify (n : ℕ) (ho : Odd n) :
    (∀ m : ℕ, m < n → m + m.primeFactors.card ≤ n) ↔
    n ∈ ({1, 3, 5, 9, 17, 33, 65, 129} : Finset ℕ) := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := ho
    rcases eq_or_ne k 0 with rfl | hk
    · decide
    have hg := h (2*k) (Nat.lt_succ_self _)
    have hm : 2 ∈ (2*k).primeFactors :=
      Nat.prime_two.mem_primeFactors (Nat.dvd_mul_right 2 k) (by omega)
    obtain ⟨a,ha⟩ := single_prime hm (by omega)
    rw [ha] at h ⊢
    have hp : 1 ≤ a := by
      by_contra! he
      rw [show a = 0 by omega,pow_zero] at ha
      omega
    have hl := exponent_lt a h
    interval_cases a <;> decide
  · exact fun h m hm => check_list n h m (mem_range.mpr hm)
