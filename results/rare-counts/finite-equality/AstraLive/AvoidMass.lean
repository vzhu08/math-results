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

def absent {k : ℕ} (A : Fin k → Event) (S : Finset (Fin k)) : Event :=
  fun u => decide (∀ i ∈ S, A i u = false)

theorem cover_avoidance (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (A : Fin k → Event) (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hc : ∀ u : List Bool, u.length = ps.length →
      (F u = .bottom ↔ ∀ i, A i u = false))
    (he : ∀ u : List Bool, u.length = ps.length → ∀ i, F u = .branch i →
      ∀ j, j ≠ i → A j u = false) :
    labelMass ps F .bottom = prob ps (absent A univ) ∧
    (∀ i, labelMass ps F .bottom + labelMass ps F (.branch i) ≤
      prob ps (absent A (univ.erase i))) := by
  induction ps generalizing F A with
  | nil =>
      have h := hc [] rfl
      constructor
      · simp [labelMass, expect, prob, absent, h]
      · intro i
        simp only [labelMass, expect, prob, absent, decide_eq_true_eq]
        by_cases hb : F [] = .bottom
        · have ha : ∀ j ∈ univ.erase i, A j [] = false :=
            fun j _ => h.mp hb j
          rw [if_pos ha]
          simp [hb]
        · by_cases hi : F [] = .branch i
          · have ha : ∀ j ∈ univ.erase i, A j [] = false :=
              fun j hj => he [] rfl i hi j (mem_erase.mp hj).1
            rw [if_pos ha]
            simp [hb, hi]
          · rw [if_neg hb, if_neg hi, zero_add]
            split
            · exact zero_le_one
            · exact le_rfl
  | cons p ps ih =>
      have hp' : ∀ q ∈ ps, 0 < q ∧ q < 1 :=
        fun q hq => hp q (List.mem_cons_of_mem p hq)
      have hpp := hp p (by simp)
      have hs := fun b : Bool =>
        ih (fun u => F (b :: u)) (fun i u => A i (b :: u)) hp'
          (by
            intro u hu
            exact hc (b :: u) (by simp [hu]))
          (by
            intro u hu
            exact he (b :: u) (by simp [hu]))
      have hsec (b : Bool) (S : Finset (Fin k)) :
          (fun u => absent A S (b :: u)) =
            absent (fun i u => A i (b :: u)) S := by
        funext u
        simp [absent]
      have h0 := hs false
      have h1 := hs true
      simp only [labelMass] at h0 h1
      constructor
      · rw [labelMass, expect, prob, hsec false, hsec true]
        rw [h0.1, h1.1]
      · intro i
        rw [labelMass, labelMass, expect, expect, prob, hsec false, hsec true]
        have hl := mul_le_mul_of_nonneg_left (h0.2 i)
          (sub_nonneg.mpr hpp.2.le)
        have hr := mul_le_mul_of_nonneg_left (h1.2 i) hpp.1.le
        apply le_trans _ (add_le_add hl hr)
        exact le_of_eq (by ring)

end StrongFKG
