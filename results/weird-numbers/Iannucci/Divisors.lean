module

public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Iannucci

open Finset

private theorem binary_indices (l a : ℕ) (ha : a < 2 ^ l) :
    ∃ s ⊆ range l, ∑ j ∈ s, (2 : ℕ) ^ j = a := by
  induction l generalizing a with
  | zero =>
      have hzero : a = 0 := by simpa using ha
      exact ⟨∅, empty_subset _, by simp [hzero]⟩
  | succ l ih =>
      by_cases h : a < 2 ^ l
      · obtain ⟨s, hs, hsum⟩ := ih a h
        exact ⟨s, hs.trans (range_mono (Nat.le_succ l)), hsum⟩
      · rw [pow_succ] at ha
        obtain ⟨s, hs, hsum⟩ := ih (a - 2 ^ l) (by omega)
        have hnot : l ∉ s := fun hl => (Nat.lt_irrefl l) (mem_range.mp (hs hl))
        refine ⟨insert l s, ?_, ?_⟩
        · exact insert_subset_iff.mpr ⟨mem_range.mpr (Nat.lt_succ_self l),
            hs.trans (range_mono (Nat.le_succ l))⟩
        · rw [sum_insert hnot, hsum]
          omega

private def InBlock (c l : ℕ) (s : Finset ℕ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∃ j < l, x = 2 ^ j * c

private theorem binary_block {l a c : ℕ} (hc : 0 < c) (ha : a < 2 ^ l) :
    ∃ s : Finset ℕ, InBlock c l s ∧ ∑ x ∈ s, x = a * c := by
  obtain ⟨indices, hind, hsum⟩ := binary_indices l a ha
  let f : ℕ ↪ ℕ := ⟨fun j => 2 ^ j * c, fun _ _ h =>
    Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) (Nat.eq_of_mul_eq_mul_right hc h)⟩
  refine ⟨indices.map f, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    exact ⟨j, mem_range.mp (hind hj), rfl⟩
  · rw [sum_map]
    change (∑ j ∈ indices, (2 : ℕ) ^ j * c) = a * c
    rw [← sum_mul, hsum]

private theorem block_proper {k l c d : ℕ} {s : Finset ℕ}
    (hs : InBlock c l s) (hl : l ≤ k + 1) (hc : 0 < c) (hd : 0 < d)
    (hcd : c ∣ d) (hstrict : l ≤ k ∨ c < d) : s ⊆ (2 ^ k * d).properDivisors := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := hs hx
  have hjk : j ≤ k := by omega
  refine Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow 2 hjk) hcd, ?_⟩
  rcases hstrict with h | h
  · have hp : (2 : ℕ) ^ j < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    exact (Nat.mul_lt_mul_of_pos_right hp hc).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd hd hcd))
  · have hp : (2 : ℕ) ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
    exact (Nat.mul_le_mul_right c hp).trans_lt (Nat.mul_lt_mul_of_pos_left h (by positivity))

private theorem blocks_disjoint {c d l m r : ℕ} {s t : Finset ℕ}
    (hs : InBlock c l s) (ht : InBlock d m t) (hr : r.Prime)
    (hrtwo : ¬ r ∣ 2) (hrc : ¬ r ∣ c) (hrd : r ∣ d) : Disjoint s t := by
  refine disjoint_left.mpr fun x hx hxt => ?_
  obtain ⟨i, _, hxi⟩ := hs hx
  obtain ⟨j, _, hxj⟩ := ht hxt
  have hxdiv : r ∣ x := hxj ▸ dvd_mul_of_dvd_right hrd (2 ^ j)
  rcases hr.dvd_mul.mp (hxi ▸ hxdiv) with h | h
  · exact hrtwo (hr.dvd_of_dvd_pow h)
  · exact hrc h

private theorem no_excess_subset {N : ℕ} (hw : N.Weird) {s : Finset ℕ}
    (hs : s ⊆ N.properDivisors) :
    (∑ x ∈ s, x) ≠ (∑ x ∈ N.divisors, x) - 2 * N := by
  intro heq
  apply hw.2
  refine ⟨hw.pos, N.properDivisors \ s, sdiff_subset, ?_⟩
  have hsplit := sum_sdiff (f := fun x : ℕ => x) hs
  have hab : N < ∑ x ∈ N.properDivisors, x := hw.1
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
  omega

/-- Reduction of weirdness for a power of two times two distinct odd primes. -/
theorem reduction {k p q : ℕ} (_hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime) (ho : 2 < p)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) :
    let M := 2 ^ (k + 1) - 1
    let a := (∑ x ∈ (2 ^ k * p * q).divisors, x) - 2 * (2 ^ k * p * q)
    M < p ∧ p < 2 * M ∧ M < a ∧ a + p * q = M * (1 + p + q) ∧
      ∀ b : ℕ, b * q ≤ a → M < (a - b * q) % p := by
  let N := 2 ^ k * p * q
  let M := 2 ^ (k + 1) - 1
  let a := (∑ x ∈ N.divisors, x) - 2 * N
  change M < p ∧ p < 2 * M ∧ M < a ∧ a + p * q = M * (1 + p + q) ∧
    ∀ b : ℕ, b * q ≤ a → M < (a - b * q) % p
  have hN : N = 2 ^ k * (p * q) := by dsimp [N]; rw [mul_assoc]
  have hM : M + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hMlt : M < 2 ^ (k + 1) := hM ▸ Nat.lt_succ_self M
  have hp2 : ¬ p ∣ 2 := fun h => (not_le_of_gt ho) (Nat.le_of_dvd (by decide) h)
  have hq2 : ¬ q ∣ 2 := fun h => (not_le_of_gt (ho.trans hpq)) (Nat.le_of_dvd (by decide) h)
  have hpqnd : ¬ p ∣ q := fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hqpn : ¬ q ∣ p := fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hp1 : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hq1 : ¬ q ∣ 1 := fun h => hq.ne_one (Nat.dvd_one.mp h)
  have hpqpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hp_lt_prod : p < p * q := by
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hq_lt_prod : q < p * q := by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have hone_lt_prod : 1 < p * q := hp.one_lt.trans hp_lt_prod
  have pp_dvd : p ∣ p * q := dvd_mul_right p q
  have qp_dvd : q ∣ p * q := dvd_mul_left q p
  have hproper {c : ℕ} {s : Finset ℕ} (hs : InBlock c (k + 1) s)
      (hc : 0 < c) (hcd : c ∣ p * q) (hlt : c < p * q) : s ⊆ N.properDivisors := by
    rw [hN]
    exact block_proper hs le_rfl hc hpqpos hcd (Or.inr hlt)
  have hMp : M < p := by
    by_contra! h
    obtain ⟨s, hs, hsum_s⟩ := binary_block hq.pos (show p < 2 ^ (k + 1) by omega)
    obtain ⟨t, ht, hsum_t⟩ := binary_block hpqpos (show 2 ^ k - 1 < 2 ^ k by
      exact Nat.sub_lt (by positivity) (by decide))
    have hdt : t ⊆ N.properDivisors := by
      rw [hN]
      exact block_proper ht (Nat.le_succ k) hpqpos hpqpos dvd_rfl (Or.inl le_rfl)
    apply hw.2
    refine ⟨hw.pos, s ∪ t, union_subset (hproper hs hq.pos qp_dvd hq_lt_prod) hdt, ?_⟩
    rw [sum_union (blocks_disjoint hs ht hp hp2 hpqnd pp_dvd), hsum_s, hsum_t]
    calc
      p * q + (2 ^ k - 1) * (p * q) = ((2 ^ k - 1) + 1) * (p * q) := by ring
      _ = N := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity)), hN]
  have hMa : M < a := by
    by_contra! h
    obtain ⟨s, hs, hsum⟩ := binary_block Nat.one_pos (show a < 2 ^ (k + 1) by omega)
    exact no_excess_subset hw (hproper hs Nat.one_pos (one_dvd _) hone_lt_prod) (by simpa using hsum)
  have hcp : (2 ^ k).Coprime p := by
    simpa using Nat.coprime_pow_primes k 1 Nat.prime_two hp (by omega)
  have hcq : (2 ^ k * p).Coprime q := by
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, (Nat.coprime_primes hp hq).mpr hpq.ne⟩
    simpa using Nat.coprime_pow_primes k 1 Nat.prime_two hq (by omega)
  have hsigma : (∑ x ∈ N.divisors, x) = M * (1 + p) * (1 + q) := by
    dsimp only [N]
    rw [hcq.sum_divisors_mul, hcp.sum_divisors_mul, Nat.sum_divisors_prime_pow Nat.prime_two,
      Nat.geomSum_eq (show (2 : ℕ) ≤ 2 by decide), hp.divisors, hq.divisors]
    simp [M, hp.ne_one.symm, hq.ne_one.symm]
  have h2N : 2 * N = (M + 1) * (p * q) := by
    rw [hM, hN, pow_succ]
    ring
  have hab := Nat.abundant_iff_sum_divisors.mp hw.1
  have hexcess : a + 2 * N = ∑ x ∈ N.divisors, x := Nat.sub_add_cancel hab.le
  have hformula : a + p * q = M * (1 + p + q) := by
    have hexpand : M * (1 + p) * (1 + q) = M * (1 + p + q) + M * (p * q) := by ring
    rw [hsigma, h2N, hexpand, add_mul, one_mul] at hexcess
    omega
  have hqsum : M * (1 + p + q) ≤ M * (q + q) := Nat.mul_le_mul_left _ (by omega)
  have hpbound : p < 2 * M := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right q h
    have hring : 2 * M * q = M * (q + q) := by ring
    omega
  have haq : a < M * p := by
    have hmul : (M + 1) * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
    have hring : M * (1 + p + q) + q = M * p + (M + 1) * q + M := by ring
    omega
  refine ⟨hMp, hpbound, hMa, hformula, ?_⟩
  intro b hb
  by_contra! hmod
  have hd : (a - b * q) / p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have hbM : b < M := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right q h
    have hpqM := Nat.mul_le_mul_left M hpq.le
    omega
  obtain ⟨sr, hsr, hsumr⟩ := binary_block Nat.one_pos
    (hmod.trans_lt hMlt)
  obtain ⟨ss, hss, hsums⟩ := binary_block hp.pos
    (show (a - b * q) / p < 2 ^ (k + 1) by omega)
  obtain ⟨sb, hsb, hsumb⟩ := binary_block hq.pos (show b < 2 ^ (k + 1) by omega)
  apply no_excess_subset hw (union_subset (union_subset
    (hproper hsr Nat.one_pos (one_dvd _) hone_lt_prod) (hproper hss hp.pos pp_dvd hp_lt_prod))
    (hproper hsb hq.pos qp_dvd hq_lt_prod))
  change (∑ x ∈ sr ∪ ss ∪ sb, x) = a
  have hrs := blocks_disjoint hsr hss hp hp2 hp1 (dvd_refl p)
  have hrb := blocks_disjoint hsr hsb hq hq2 hq1 (dvd_refl q)
  have hsb_disj := blocks_disjoint hss hsb hq hq2 hqpn (dvd_refl q)
  rw [sum_union (disjoint_union_left.mpr ⟨hrb, hsb_disj⟩), sum_union hrs, hsumr, hsums, hsumb, mul_one]
  rw [mul_comm ((a - b * q) / p) p, Nat.mod_add_div, Nat.sub_add_cancel hb]

end Iannucci
