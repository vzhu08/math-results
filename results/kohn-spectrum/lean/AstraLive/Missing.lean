import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.GeomSum

namespace Kohn

theorem missing {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (h : M ∣ N)
    (hb : ¬ M * (∏ p ∈ M.primeFactors, p) ∣ N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (∀ i : ℕ, 0 < i → i < p → ¬ M ∣ (N / p)*i) := by
  have hsub : ¬ M.primeFactors ⊆ (N / M).primeFactors := by
    intro hs
    have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
      (Nat.prod_primeFactors_dvd (N / M))
    exact hb (by simpa only [Nat.mul_div_cancel' h] using Nat.mul_dvd_mul_left M hd)
  obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp hsub
  obtain ⟨hpr, hpm, _⟩ := Nat.mem_primeFactors.mp hp
  have hpn := hpm.trans h
  have hq : 0 < N / M := Nat.div_pos (Nat.le_of_dvd hN h) hM
  refine ⟨p, hpr, hpn, ?_⟩
  intro i hi hip hd
  have hd' : p ∣ N / M * i := by
    apply Nat.dvd_of_mul_dvd_mul_left hM
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' h]
    have ht := Nat.mul_dvd_mul_left p hd
    rw [Nat.mul_comm p M, ← Nat.mul_assoc, Nat.mul_div_cancel' hpn] at ht
    exact ht
  exact hp' (Nat.mem_primeFactors.mpr
    ⟨hpr, (hpr.dvd_mul.mp hd').resolve_right (Nat.not_dvd_of_pos_of_lt hi hip), hq.ne'⟩)

theorem block_sum {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hd : p ∣ N)
    {z : ℂ} (hz : orderOf z = N) :
    (∑ i ∈ Finset.range p, z^((N/p)*i)) = 0 := by
  have hpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hd) hp.pos
  have hne : z ^ (N/p) ≠ 1 :=
    pow_ne_one_of_lt_orderOf hpos.ne' (by rw [hz]; exact Nat.div_lt_self hN hp.one_lt)
  simp_rw [pow_mul z (N / p)]
  rw [geom_sum_eq hne, ← pow_mul, Nat.div_mul_cancel hd, ← hz, pow_orderOf_eq_one,
    sub_self, zero_div]

end Kohn
