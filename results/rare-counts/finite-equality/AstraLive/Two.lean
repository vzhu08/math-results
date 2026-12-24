import AstraLive.Transitions
import AstraLive.Harris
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

def topOr {k : ℕ} (F : List Bool → Level k) (i : Fin k) : Event :=
  fun u => decide (F u = .top ∨ F u = .branch i)

theorem two_branch_equality (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (i j : Fin k) (hne : i ≠ j) (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hm : ∀ u v, List.Forall₂ (· ≤ ·) u v → Level.rel (F u) (F v))
    (ht : labelMass ps F .bottom + labelMass ps F .top +
      labelMass ps F (.branch i) + labelMass ps F (.branch j) = 1) :
    labelMass ps F .bottom * labelMass ps F .top =
      labelMass ps F (.branch i) * labelMass ps F (.branch j) ↔
    ∀ t, ¬ (influential ps.length (topOr F i) t ∧ influential ps.length (topOr F j) t) := by
  have hinc : ∀ a : Fin k, Increasing (topOr F a) := by
    intro a u v huv
    have h := hm u v huv
    simp only [topOr, Bool.le_iff_imp, decide_eq_true_eq]
    cases hu : F u <;> cases hv : F v <;>
      simp [hu, hv, Level.rel] at h ⊢
    all_goals subst_vars; simp_all
  have hmass : ∀ (qs : List ℝ) (G : List Bool → Level k) (a : Fin k),
      prob qs (topOr G a) =
        labelMass qs G .top + labelMass qs G (.branch a) := by
    intro qs
    induction qs with
    | nil =>
        intro G a
        cases h : G [] <;> simp [prob, topOr, labelMass, expect, h]
    | cons p qs ih =>
        intro G a
        rw [prob]
        change (1 - p) * prob qs (topOr (fun u => G (false :: u)) a) +
          p * prob qs (topOr (fun u => G (true :: u)) a) = _
        rw [ih, ih]
        simp only [labelMass, expect]
        ring
  have hjoint : ∀ (qs : List ℝ) (G : List Bool → Level k),
      prob qs (fun u => topOr G i u && topOr G j u) =
        labelMass qs G .top := by
    intro qs
    induction qs with
    | nil =>
        intro G
        cases h : G [] with
        | bottom => simp [prob, topOr, labelMass, expect, h]
        | top => simp [prob, topOr, labelMass, expect, h]
        | branch a =>
            by_cases ha : a = i
            · subst a
              simp [prob, topOr, labelMass, expect, h, hne]
            · simp [prob, topOr, labelMass, expect, h, ha]
    | cons p qs ih =>
        intro G
        rw [prob]
        change (1 - p) * prob qs (fun u =>
          topOr (fun w => G (false :: w)) i u &&
          topOr (fun w => G (false :: w)) j u) +
          p * prob qs (fun u =>
          topOr (fun w => G (true :: w)) i u &&
          topOr (fun w => G (true :: w)) j u) = _
        rw [ih, ih]
        simp only [labelMass, expect]
  have hcov : Cov ps (topOr F i) (topOr F j) =
      labelMass ps F .bottom * labelMass ps F .top -
        labelMass ps F (.branch i) * labelMass ps F (.branch j) := by
    unfold Cov
    rw [hjoint, hmass, hmass]
    have hd : labelMass ps F .bottom =
        1 - labelMass ps F .top - labelMass ps F (.branch i) -
          labelMass ps F (.branch j) := by
      linarith only [ht]
    rw [hd]
    ring
  rw [← (harris_support_equality ps (topOr F i) (topOr F j)
    hp (hinc i) (hinc j)).2, hcov, sub_eq_zero]

end StrongFKG
