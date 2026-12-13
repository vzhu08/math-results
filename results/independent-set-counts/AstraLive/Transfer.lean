import AstraLive.Trees
import AstraLive.Lower
import AstraLive.Logarithm

/-! Strengthen the numerical lower exponent in Theorem 1.3 of
Chan, Heilman and Panova, arXiv:2604.19094v1, for all finite trees. -/

open Finset
namespace Spine

theorem tree_abundance (N : ℕ) (hN : 129 ≤ N) :
    N ^ 13 ≤ 129 ^ 13 * (treeValues N).card ^ 20 :=
  (restricted_abundance N hN).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (card_le_card (restricted_subset_trees N)) _))

theorem tree_exponent :
    (13 : ℝ) / 20 ≤ Filter.liminf
      (fun N : ℕ => Real.log (treeValues N).card / Real.log N) Filter.atTop := by
  refine exponent_of_bound (fun N ↦ (treeValues N).card) ?_ tree_abundance
  intro N
  classical
  have hs : treeValues N ⊆ Icc 1 N := filter_subset _ _
  exact (card_le_card hs).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])

end Spine
