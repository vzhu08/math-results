import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

open MvPolynomial Finset

namespace Amrr

private def elementary {α R : Type*} [CommRing R] (s : Finset α) (v : α → R) (k : ℕ) :=
  ∑ t ∈ powersetCard k s, ∏ i ∈ t, v i

/-- Pair each selection with the selection also containing j. Only the full set
lacks a spare factor of c. In particular, no cancellation by c is needed. -/
private lemma split_product {α R : Type*} [DecidableEq α] [CommRing R]
    {s : Finset α} {j : α} (hj : j ∉ s) (v : α → R) (b c d : R) (hv : v j = d * c) :
    (1 + b*d) * (∏ i ∈ s, (b * v i + c)) =
      (∑ k ∈ range (s.card + 1), elementary (insert j s) v k * c^(s.card-k) * b^k) +
        (d * ∏ i ∈ s, v i) * b^(s.card+1) := by
  let term := fun t : Finset α =>
    if t.card ≤ s.card then (∏ i ∈ t, v i) * c^(s.card - t.card) * b^t.card
    else (d * ∏ i ∈ s, v i) * b^(s.card+1)
  calc
    _ = ∑ t ∈ (insert j s).powerset, term t := by
      rw [Finset.prod_add, sum_powerset_insert hj, ← sum_add_distrib, Finset.mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have hts := mem_powerset.mp ht
      have hcard := card_le_card hts
      have hjt : j ∉ t := fun h => hj (hts h)
      rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset hts]
      dsimp only [term]
      rw [ite_eq_left hcard, card_insert_of_notMem hjt]
      by_cases h : t.card = s.card
      · have heq := eq_of_subset_of_card_le hts h.ge
        subst t
        rw [ite_eq_right (Nat.not_succ_le_self s.card), Nat.sub_self, pow_zero, pow_succ]
        ring
      · have hk : t.card + 1 ≤ s.card := Nat.lt_of_le_of_ne hcard h
        have hpow : c^(s.card-t.card) = c^(s.card-(t.card+1)) * c := by
          rw [← pow_succ, show s.card - (t.card + 1) + 1 = s.card - t.card by omega]
        rw [ite_eq_left hk, prod_insert hjt, hv, hpow, pow_succ b t.card]
        ring
    _ = _ := by
      have hfull : powersetCard (s.card+1) (insert j s) = {insert j s} := by
        simpa only [card_insert_of_notMem hj] using powersetCard_self (insert j s)
      have hlast : term (insert j s) = (d * ∏ i ∈ s, v i) * b^(s.card+1) := by
        simp [term, card_insert_of_notMem hj]
      rw [sum_powerset, card_insert_of_notMem hj, sum_range_succ, hfull, sum_singleton, hlast]
      apply congrArg (· + (d * ∏ i ∈ s, v i) * b^(s.card+1))
      refine sum_congr rfl fun k hk => ?_
      rw [elementary, Finset.sum_mul, Finset.sum_mul]
      refine sum_congr rfl fun t ht => ?_
      have htk := (mem_powersetCard.mp ht).2
      have hks : k ≤ s.card := Nat.le_of_lt_succ (mem_range.mp hk)
      dsimp only [term]
      rw [htk, ite_eq_left hks]

private lemma swap_elementary {r : ℕ} {i j : Fin r} (hi : i < j)
    (v : Fin r → MvPolynomial (Fin r) ℚ)
    (hv : ∀ t, rename (Equiv.swap i j) (v t) = v (Equiv.swap i j t)) (k : ℕ) :
    rename (Equiv.swap i j) (elementary (Iic j) v k) = elementary (Iic j) v k := by
  let e := (Equiv.swap i j).toEmbedding
  have hset : (Iic j).map e = Iic j := by
    apply map_eq_of_subset
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hx
    change (Equiv.swap i j) t ∈ Iic j
    by_cases hti : t = i
    · rw [hti, Equiv.swap_apply_left]
      exact mem_Iic.mpr le_rfl
    by_cases htj : t = j
    · rw [htj, Equiv.swap_apply_right]
      exact mem_Iic.mpr hi.le
    rw [Equiv.swap_apply_of_ne_of_ne hti htj]
    exact ht
  calc
    _ = elementary ((Iic j).map e) v k := by
      unfold elementary
      rw [map_sum, powersetCard_map, Finset.sum_map]
      refine sum_congr rfl fun t _ => ?_
      change rename (Equiv.swap i j) (∏ x ∈ t, v x) = ∏ x ∈ t.map e, v x
      rw [map_prod, Finset.prod_map]
      exact prod_congr rfl fun x _ => hv x
    _ = _ := by rw [hset]

end Amrr

theorem Amrr.expand_left {r : ℕ} (j : Fin r)
    (a u : Fin r → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ)
    (ha : ∀ i t, rename (Equiv.swap i j) (a t) = a (Equiv.swap i j t))
    (hu : ∀ i t, rename (Equiv.swap i j) (u t) = u (Equiv.swap i j t)) :
    ∃ (E : ℕ → MvPolynomial (Fin r) ℚ) (z : MvPolynomial (Fin r) ℚ),
      E 0 = 1 ∧ (∀ i : Fin r, i < j → ∀ k, rename (Equiv.swap i j) (E k) = E k) ∧
      (1 - b * u j) * (∏ i ∈ Iio j, (a j - b * u i * a i)) =
        (∑ k ∈ range (j.val + 1), E k * a j ^ (j.val - k) * b ^ k) + z * b ^ (j.val + 1) := by
  let v := fun i => -u i * a i
  refine ⟨Amrr.elementary (Iic j) v, -u j * ∏ i ∈ Iio j, v i, ?_, ?_, ?_⟩
  · simp [Amrr.elementary]
  · intro i hi k
    refine Amrr.swap_elementary hi v ?_ k
    intro t
    simp only [v, map_mul, map_neg, ha, hu]
  · have hj : j ∉ Iio j := by simp
    have hin : insert j (Iio j) = Iic j := by rw [Iic_eq_cons_Iio, cons_eq_insert]
    have hprod : (∏ i ∈ Iio j, (b * v i + a j)) =
        ∏ i ∈ Iio j, (a j - b * u i * a i) := by
      refine prod_congr rfl fun i _ => ?_
      dsimp only [v]
      ring
    have h := Amrr.split_product hj v b (a j) (-u j) rfl
    rw [hprod, hin, Fin.card_Iio, mul_neg, ← sub_eq_add_neg] at h
    exact h
