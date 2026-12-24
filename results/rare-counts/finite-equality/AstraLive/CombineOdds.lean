import AstraLive.Gap
import AstraLive.Transitions
import AstraLive.Partition
import AstraLive.Harris
import AstraLive.Independence
import AstraLive.AvoidMass
import AstraLive.Odds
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

theorem disjoint_cover_product (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (A : Fin k → Event) (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hd : 0 < labelMass ps F .bottom)
    (hc : ∀ u : List Bool, u.length = ps.length →
      (F u = .bottom ↔ ∀ i, A i u = false))
    (he : ∀ u : List Bool, u.length = ps.length → ∀ i, F u = .branch i →
      ∀ j, j ≠ i → A j u = false)
    (hi : ∀ i l, i ≠ l → ∀ j, ¬ (influential ps.length (A i) j ∧ influential ps.length (A l) j)) :
    labelMass ps F .bottom * ∏ i, (1+labelMass ps F (.branch i)/labelMass ps F .bottom) ≤ 1 := by
  obtain ⟨hbottom, hbranch⟩ := cover_avoidance k ps F A hp hc he
  have hprob (qs : List ℝ) (B : Event)
      (hq : ∀ p ∈ qs, 0 < p ∧ p < 1) :
      0 ≤ prob qs B ∧ prob qs B ≤ 1 := by
    induction qs generalizing B with
    | nil =>
        cases h : B [] <;> norm_num [prob, h]
    | cons p qs ih =>
        have hpp := hq p (by simp)
        have hqs : ∀ q ∈ qs, 0 < q ∧ q < 1 :=
          fun q h => hq q (List.mem_cons_of_mem p h)
        have h0 := ih (fun u => B (false :: u)) hqs
        have h1 := ih (fun u => B (true :: u)) hqs
        have hp0 : 0 ≤ p := hpp.1.le
        have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hpp.2.le
        rw [prob]
        constructor
        · exact add_nonneg (mul_nonneg hp1 h0.1) (mul_nonneg hp0 h1.1)
        · have hl := mul_le_mul_of_nonneg_left h0.2 hp1
          have hr := mul_le_mul_of_nonneg_left h1.2 hp0
          linarith
  apply avoidance_product_bound k (labelMass ps F .bottom)
    (fun i => labelMass ps F (.branch i)) (fun i => prob ps (A i)) hd
  · intro i
    exact label_nonneg k ps F hp (.branch i)
  · intro i
    exact hprob ps (A i) hp
  · exact hbottom.trans (disjoint_avoidance k ps A univ hp hi)
  · intro i
    exact (hbranch i).trans
      (disjoint_avoidance k ps A (univ.erase i) hp hi).le

end StrongFKG
