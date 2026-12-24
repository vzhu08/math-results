import AstraLive.Gap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace StrongFKG

noncomputable def pairMassOn {α : Type*} (S : Finset α) (s : α → ℝ) : ℝ :=
  ((∑ i ∈ S, s i)^2 - ∑ i ∈ S, (s i)^2) / 2

theorem product_pair_bound {α : Type*} [DecidableEq α] (S : Finset α) (s : α → ℝ)
    (hs : ∀ i ∈ S, 0 ≤ s i) :
    1+(∑ i ∈ S, s i)+pairMassOn S s ≤ ∏ i ∈ S, (1+s i) ∧
      ((∃ i ∈ S, ∃ j ∈ S, ∃ l ∈ S,
        i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ 0 < s i ∧ 0 < s j ∧ 0 < s l) →
        1+(∑ i ∈ S, s i)+pairMassOn S s < ∏ i ∈ S, (1+s i)) := by
  have hins (a : α) (T : Finset α) (ha : a ∉ T) :
      pairMassOn (insert a T) s =
        pairMassOn T s + s a * (∑ i ∈ T, s i) := by
    unfold pairMassOn
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    ring
  have hnonneg (T : Finset α) (ht : ∀ i ∈ T, 0 ≤ s i) :
      0 ≤ pairMassOn T s := by
    induction T using Finset.induction_on with
    | empty =>
      simp [pairMassOn]
    | @insert a T ha ih =>
      have ha0 := ht a (Finset.mem_insert_self a T)
      have ht' : ∀ i ∈ T, 0 ≤ s i :=
        fun i hi => ht i (Finset.mem_insert_of_mem hi)
      rw [hins a T ha]
      exact add_nonneg (ih ht') (mul_nonneg ha0 (Finset.sum_nonneg ht'))
  have hpos (T : Finset α) (ht : ∀ i ∈ T, 0 ≤ s i)
      (j l : α) (hj : j ∈ T) (hl : l ∈ T) (hjl : j ≠ l)
      (hj0 : 0 < s j) (hl0 : 0 < s l) :
      0 < pairMassOn T s := by
    have ht' : ∀ i ∈ T.erase j, 0 ≤ s i :=
      fun i hi => ht i (Finset.mem_erase.mp hi).2
    have hl' : l ∈ T.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hjl, hl⟩
    have hsum : 0 < ∑ i ∈ T.erase j, s i :=
      lt_of_lt_of_le hl0 (Finset.single_le_sum ht' hl')
    have he := hins j (T.erase j) (Finset.notMem_erase j T)
    rw [Finset.insert_erase hj] at he
    rw [he]
    exact add_pos_of_nonneg_of_pos (hnonneg _ ht') (mul_pos hj0 hsum)
  have hbound (T : Finset α) (ht : ∀ i ∈ T, 0 ≤ s i) :
      1 + (∑ i ∈ T, s i) + pairMassOn T s ≤ ∏ i ∈ T, (1 + s i) := by
    induction T using Finset.induction_on with
    | empty =>
      simp [pairMassOn]
    | @insert a T ha ih =>
      have ha0 := ht a (Finset.mem_insert_self a T)
      have ht' : ∀ i ∈ T, 0 ≤ s i :=
        fun i hi => ht i (Finset.mem_insert_of_mem hi)
      have hmul := mul_le_mul_of_nonneg_left (ih ht')
        (add_nonneg (show (0 : ℝ) ≤ 1 by positivity) ha0)
      have hrem := mul_nonneg ha0 (hnonneg T ht')
      rw [Finset.sum_insert ha, hins a T ha, Finset.prod_insert ha]
      linarith only [hmul, hrem]
  refine ⟨hbound S hs, ?_⟩
  rintro ⟨i, hi, j, hj, l, hl, hij, hil, hjl, hi0, hj0, hl0⟩
  have ht : ∀ a ∈ S.erase i, 0 ≤ s a :=
    fun a ha => hs a (Finset.mem_erase.mp ha).2
  have hj' : j ∈ S.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hl' : l ∈ S.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hil, hl⟩
  have hp := hpos (S.erase i) ht j l hj' hl' hjl hj0 hl0
  have hrem := mul_pos hi0 hp
  have hmul := mul_le_mul_of_nonneg_left (hbound (S.erase i) ht)
    (show 0 ≤ 1 + s i by positivity)
  have he : 1 + (∑ a ∈ insert i (S.erase i), s a) +
      pairMassOn (insert i (S.erase i)) s <
      ∏ a ∈ insert i (S.erase i), (1 + s a) := by
    have hi' := Finset.notMem_erase i S
    rw [Finset.sum_insert hi', hins i (S.erase i) hi',
      Finset.prod_insert hi']
    linarith only [hmul, hrem]
  rw [Finset.insert_erase hi] at he
  exact he

theorem gap_product_excludes_three (k : ℕ) (d u : ℝ) (s : Fin k → ℝ)
    (hd : 0 < d) (hs : ∀ i, 0 ≤ s i) (hpartition : d+u+(∑ i,s i)=1)
    (hgap : gap d u s = 0)
    (hprod : d * ∏ i, (1+s i/d) ≤ 1) :
    ¬ (∃ i j l : Fin k,
      i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ 0 < s i ∧ 0 < s j ∧ 0 < s l) := by
  rintro ⟨i, j, l, hij, hil, hjl, hi, hj, hl⟩
  have ht : ∀ a ∈ (univ : Finset (Fin k)), 0 ≤ s a / d :=
    fun a _ => div_nonneg (hs a) hd.le
  have hstrict := (product_pair_bound univ (fun a => s a / d) ht).2
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, l, Finset.mem_univ l,
      hij, hil, hjl, div_pos hi hd, div_pos hj hd, div_pos hl hd⟩
  have hsum : (∑ a, s a / d) = (∑ a, s a) / d := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum_sq : (∑ a, (s a / d)^2) = (∑ a, (s a)^2) / d^2 := by
    simp only [div_pow]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hpair :
      pairMassOn univ (fun a => s a / d) = distinctPairMass s / d^2 := by
    unfold pairMassOn distinctPairMass
    rw [hsum, hsum_sq, div_pow]
    ring
  have hmass : distinctPairMass s = d * u := by
    unfold gap at hgap
    exact (sub_eq_zero.mp hgap).symm
  have heq :
      d * (1 + (∑ a, s a / d) + pairMassOn univ (fun a => s a / d)) = 1 := by
    rw [hsum, hpair, hmass]
    calc
      d * (1 + (∑ a, s a) / d + d * u / d^2) =
          d + u + (∑ a, s a) := by
            field_simp
            <;> ring
      _ = 1 := hpartition
  have hlt := mul_lt_mul_of_pos_left hstrict hd
  rw [heq] at hlt
  exact (not_lt_of_ge hprod) hlt

end StrongFKG
