import AstraLive.Gap
import AstraLive.Transitions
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

theorem label_partition (k : ℕ) (ps : List ℝ) (F : List Bool → Level k) :
    labelMass ps F .bottom + labelMass ps F .top +
      (∑ i, labelMass ps F (.branch i)) = 1 := by
  induction ps generalizing F with
  | nil =>
      simp only [labelMass, expect]
      cases h : F [] with
      | bottom => simp
      | branch j => simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
      | top => simp
  | cons p ps ih =>
      have h₀ := ih (fun u => F (false :: u))
      have h₁ := ih (fun u => F (true :: u))
      simp only [labelMass, expect] at h₀ h₁ ⊢
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        _ = (1-p) * (expect ps (fun u =>
                if F (false :: u) = .bottom then 1 else 0) +
              expect ps (fun u =>
                if F (false :: u) = .top then 1 else 0) +
              (∑ i, expect ps (fun u =>
                if F (false :: u) = .branch i then 1 else 0))) +
            p * (expect ps (fun u =>
                if F (true :: u) = .bottom then 1 else 0) +
              expect ps (fun u =>
                if F (true :: u) = .top then 1 else 0) +
              (∑ i, expect ps (fun u =>
                if F (true :: u) = .branch i then 1 else 0))) := by ring
        _ = 1 := by rw [h₀, h₁]; ring

theorem label_nonneg (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1) (a : Level k) :
    0 ≤ labelMass ps F a := by
  unfold labelMass
  exact (expect_nonneg_zero ps
    (fun u => if F u = a then (1 : ℝ) else 0) hp (by
      intro u _
      split
      · exact zero_le_one
      · exact le_rfl)).1

theorem bottom_positive_of_two (k : ℕ) (d u : ℝ) (s : Fin k → ℝ)
    (hd : 0 ≤ d) (hs : ∀ i, 0 ≤ s i) (heq : gap d u s = 0)
    (htwo : ∃ i j, i ≠ j ∧ 0 < s i ∧ 0 < s j) : 0 < d := by
  obtain ⟨i, j, hij, hi, hj⟩ := htwo
  obtain ⟨hm, hz⟩ := distinct_pair_mass_zero k s hs
  have hmpos : 0 < distinctPairMass s := by
    apply lt_of_le_of_ne hm
    intro h
    exact (mul_pos hi hj).ne' (hz.mp h.symm i j hij)
  unfold gap at heq
  have hdu : 0 < d * u := by linarith
  apply lt_of_le_of_ne hd
  intro h
  rw [← h, zero_mul] at hdu
  exact (lt_irrefl 0) hdu

theorem few_branches_equality (k : ℕ) (d u : ℝ) (s : Fin k → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hfew : ∀ i j, i ≠ j → s i = 0 ∨ s j = 0) :
    gap d u s = 0 ↔ d*u = 0 := by
  have hm : distinctPairMass s = 0 := by
    apply (distinct_pair_mass_zero k s hs).2.mpr
    intro i j hij
    exact mul_eq_zero.mpr (hfew i j hij)
  unfold gap
  rw [hm, sub_zero]

end StrongFKG
