import AstraLive.Gap
import AstraLive.Transitions
import AstraLive.Partition
import AstraLive.Harris
import AstraLive.Two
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

theorem two_gap_iff (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (i j : Fin k) (hne : i ≠ j) (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hm : ∀ u v, List.Forall₂ (· ≤ ·) u v → Level.rel (F u) (F v))
    (hoff : ∀ l, l ≠ i → l ≠ j → labelMass ps F (.branch l) = 0) :
    gap (labelMass ps F .bottom) (labelMass ps F .top)
      (fun l => labelMass ps F (.branch l)) = 0 ↔
    ∀ t, ¬ (influential ps.length (topOr F i) t ∧ influential ps.length (topOr F j) t) := by
  let s : Fin k → ℝ := fun l => labelMass ps F (.branch l)
  have hz (l : Fin k) (hl : l ∉ ({i, j} : Finset (Fin k))) : s l = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hoff l hl.1 hl.2
  have hsum : (∑ l, s l) = s i + s j := by
    calc
      _ = ∑ l ∈ ({i, j} : Finset (Fin k)), s l := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl
        exact hz l hl
      _ = _ := by simp [hne]
  have hsq : (∑ l, (s l)^2) = (s i)^2 + (s j)^2 := by
    calc
      _ = ∑ l ∈ ({i, j} : Finset (Fin k)), (s l)^2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl
        simp [hz l hl]
      _ = _ := by simp [hne]
  have hmass : distinctPairMass s = s i * s j := by
    unfold distinctPairMass
    rw [hsum, hsq]
    ring
  have ht := label_partition k ps F
  change labelMass ps F .bottom + labelMass ps F .top + (∑ l, s l) = 1 at ht
  rw [hsum, ← add_assoc] at ht
  change gap (labelMass ps F .bottom) (labelMass ps F .top) s = 0 ↔ _
  unfold gap
  rw [hmass, sub_eq_zero]
  exact two_branch_equality k ps F i j hne hp hm ht

end StrongFKG
