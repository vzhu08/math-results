import AstraLive.Gap
import AstraLive.Transitions
import AstraLive.Partition
import AstraLive.Product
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

theorem other_branches_zero (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (i j : Fin k) (hne : i ≠ j) (hi : 0 < labelMass ps F (.branch i))
    (hj : 0 < labelMass ps F (.branch j))
    (heq : gap (labelMass ps F .bottom) (labelMass ps F .top)
      (fun a => labelMass ps F (.branch a)) = 0)
    (hprod : 0 < labelMass ps F .bottom →
      labelMass ps F .bottom * ∏ a, (1+labelMass ps F (.branch a)/labelMass ps F .bottom) ≤ 1) :
    ∀ a, a ≠ i → a ≠ j → labelMass ps F (.branch a) = 0 := by
  have hs : ∀ a : Fin k, 0 ≤ labelMass ps F (.branch a) :=
    fun a => label_nonneg k ps F hp (.branch a)
  have hd := bottom_positive_of_two k _ _ _
    (label_nonneg k ps F hp .bottom) hs heq ⟨i, j, hne, hi, hj⟩
  have hex := gap_product_excludes_three k _ _ _ hd hs
    (label_partition k ps F) heq (hprod hd)
  intro a hai haj
  apply le_antisymm _ (hs a)
  apply le_of_not_gt
  intro ha
  exact hex ⟨i, j, a, hne, Ne.symm hai, Ne.symm haj, hi, hj, ha⟩

end StrongFKG
