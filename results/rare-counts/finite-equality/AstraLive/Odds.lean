import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace StrongFKG

theorem branch_odds_product (k : ℕ) (d : ℝ) (s a : Fin k → ℝ)
    (hd : 0 < d) (hs : ∀ i, 0 ≤ s i) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (havoid : d = ∏ i, (1-a i))
    (hexclusive : ∀ i, s i ≤ a i * ∏ j ∈ univ.erase i, (1-a j)) :
    d * ∏ i, (1+s i/d) ≤ 1 := by
  have hfactor (i : Fin k) :
      d = (1 - a i) * ∏ j ∈ univ.erase i, (1 - a j) := by
    exact havoid.trans
      (Finset.mul_prod_erase univ (fun j => 1 - a j) (mem_univ i)).symm
  have hpoint (i : Fin k) : (1 - a i) * (1 + s i / d) ≤ 1 := by
    have hq : 0 ≤ 1 - a i := sub_nonneg.mpr (ha i).2
    have hsum : d + s i ≤ ∏ j ∈ univ.erase i, (1 - a j) := by
      nlinarith [hfactor i, hexclusive i]
    have hmul := mul_le_mul_of_nonneg_left hsum hq
    rw [← hfactor i] at hmul
    calc
      (1 - a i) * (1 + s i / d) =
          ((1 - a i) * (d + s i)) / d := by
            field_simp
            <;> ring
      _ ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hmul)
  have hnonneg (i : Fin k) : 0 ≤ (1 - a i) * (1 + s i / d) := by
    exact mul_nonneg (sub_nonneg.mpr (ha i).2)
      (add_nonneg zero_le_one (div_nonneg (hs i) hd.le))
  have hprod (t : Finset (Fin k)) :
      ∏ i ∈ t, ((1 - a i) * (1 + s i / d)) ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi]
      calc
        (1 - a i) * (1 + s i / d) *
            (∏ j ∈ t, ((1 - a j) * (1 + s j / d))) ≤
            (1 - a i) * (1 + s i / d) * 1 :=
          mul_le_mul_of_nonneg_left ih (hnonneg i)
        _ = (1 - a i) * (1 + s i / d) := mul_one _
        _ ≤ 1 := hpoint i
  calc
    d * ∏ i, (1 + s i / d) =
        ∏ i, ((1 - a i) * (1 + s i / d)) := by
          rw [Finset.prod_mul_distrib, ← havoid]
    _ ≤ 1 := hprod univ

theorem avoidance_product_bound (k : ℕ) (d : ℝ) (s a : Fin k → ℝ)
    (hd : 0 < d) (hs : ∀ i, 0 ≤ s i) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (havoid : d = ∏ i, (1-a i))
    (hother : ∀ i, d + s i ≤ ∏ j ∈ univ.erase i, (1-a j)) :
    d * ∏ i, (1+s i/d) ≤ 1 := by
  apply branch_odds_product k d s a hd hs ha havoid
  intro i
  have hfactor :
      d = (1 - a i) * ∏ j ∈ univ.erase i, (1 - a j) := by
    exact havoid.trans
      (Finset.mul_prod_erase univ (fun j => 1 - a j) (mem_univ i)).symm
  nlinarith [hfactor, hother i]

end StrongFKG
