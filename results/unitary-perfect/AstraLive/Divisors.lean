import AstraLive.Residual
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Starting at the divisor-sum definition. Adding a coprime prime power
gives two disjoint copies of the old unitary divisors, one scaled. -/

namespace Unitary

def unitary (n : ℕ) : Finset ℕ := n.divisors.filter fun d => Nat.Coprime d (n/d)

theorem mem_unitary {n x : ℕ} (hn : 0 < n) :
    x ∈ unitary n ↔ ∃ y, n = x*y ∧ Nat.Coprime x y := by
  simp only [unitary, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hc⟩
    exact ⟨n/x, (Nat.mul_div_cancel' hd).symm, hc⟩
  · rintro ⟨y, he, hc⟩
    have hx : 0 < x := Nat.pos_of_dvd_of_pos ⟨y, he⟩ hn
    rw [Nat.div_eq_of_eq_mul_right hx he]
    exact ⟨⟨⟨y, he⟩, hn.ne'⟩, hc⟩

theorem Component.whole {x y c : ℕ} (h : Component c)
    (hd : c ∣ x*y) (hc : Nat.Coprime x y) : c ∣ x ∨ c ∣ y := by
  obtain ⟨p,e,hp,_,rfl⟩ := h
  by_cases hx : p ∣ x
  · have hpy : Nat.Coprime p y := hc.coprime_dvd_left hx
    exact Or.inl ((hpy.pow_left e).dvd_of_dvd_mul_right hd)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hx).pow_left e).dvd_of_dvd_mul_left hd)

theorem unitary_step {c d : ℕ} (hc : Component c) (hd : 0 < d) (h : Nat.Coprime c d) :
    unitary (c*d) = unitary d ∪ (unitary d).image (fun x => c*x) := by
  have cp := Nat.lt_trans Nat.zero_lt_one hc.one_lt
  ext x
  rw [mem_unitary (Nat.mul_pos cp hd), Finset.mem_union, Finset.mem_image, mem_unitary hd]
  constructor
  · rintro ⟨y, he, hxy⟩
    rcases hc.whole (x := x) (y := y) ⟨d, he.symm⟩ hxy with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [mul_assoc] at he
      exact Or.inr ⟨z, (mem_unitary hd).mpr ⟨y, Nat.eq_of_mul_eq_mul_left cp he,
        (Nat.coprime_mul_iff_left.mp hxy).2⟩, rfl⟩
    · rw [mul_left_comm x c] at he
      exact Or.inl ⟨z, Nat.eq_of_mul_eq_mul_left cp he,
        (Nat.coprime_mul_iff_right.mp hxy).2⟩
  · rintro (⟨y, he, hxy⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨c*y, by rw [he, mul_left_comm c x], (h.coprime_dvd_right
        (show x ∣ d from ⟨y, he⟩)).symm.mul_right hxy⟩
    · obtain ⟨y, he, hzy⟩ := (mem_unitary hd).mp hz
      have hy : y ∣ d := ⟨z, by rw [he, mul_comm]⟩
      exact ⟨y, by rw [he, mul_assoc], (h.coprime_dvd_right hy).mul_left hzy⟩

theorem divisor_formula {xs : List ℕ} (hp : xs.Pairwise Nat.Coprime)
    (hc : ∀ x ∈ xs, Component x) : (unitary xs.prod).sum id = succs xs := by
  induction xs with
  | nil =>
    have : unitary 1 = {1} := by decide +kernel
    simp [this]
  | cons c xs ih =>
    have h := hc c (by simp)
    have cp := Nat.lt_trans Nat.zero_lt_one h.one_lt
    have ht : ∀ x ∈ xs, Component x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hp
    have hcop := cop_prod ha
    have hd : Disjoint (unitary xs.prod) ((unitary xs.prod).image (fun x => c*x)) := by
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨z, he, _⟩ := (mem_unitary (prod_pos ht)).mp hy
      have hh : c ∣ xs.prod := ⟨x*z, by rw [he, mul_assoc]⟩
      exact h.one_lt.ne ((Nat.coprime_self _).mp (hcop.coprime_dvd_right hh)).symm
    rw [List.prod_cons, unitary_step h (prod_pos ht) hcop, Finset.sum_union hd,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left cp he)]
    change (unitary xs.prod).sum id + ∑ i ∈ unitary xs.prod, c * id i = _
    rw [← Finset.mul_sum, ih hs ht, succs_cons, add_mul, one_mul, add_comm]

theorem decompose (n : ℕ) (hn : 0 < n) :
    ∃ xs : List ℕ, xs.prod = n ∧ xs.Pairwise Nat.Coprime ∧ ∀ c ∈ xs, Component c := by
  let f (p : ℕ) := p ^ n.factorization p
  refine ⟨n.primeFactors.toList.map f, ?_, ?_, ?_⟩
  · rw [← List.prod_toFinset f n.primeFactors.nodup_toList, Finset.toList_toFinset]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  · apply List.pairwise_map.mpr
    apply n.primeFactors.nodup_toList.pairwise_of_forall_ne
    intro p hp q hq hne
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp))
      (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hq)) hne
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hmem := Finset.mem_toList.mp hp
    refine ⟨p, n.factorization p, Nat.prime_of_mem_primeFactors hmem, ?_, rfl⟩
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show p ∈ n.factorization.support from hmem))

end Unitary
