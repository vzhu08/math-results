import AstraLive.Frontier
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Every parent distributes at least its own weight to its five children.
The unhit initial state forces at least that much weight past the cutoff. -/

open Finset
namespace Spine.Lower

variable (f : ℕ × ℕ → ℝ)

private theorem distribute (N : ℕ)
    (hs : ∀ p, strict p → f p ≤ ∑ a ∈ range 5, f (step a p)) :
    ∑ p ∈ parents N, f p ≤ ∑ p ∈ offspring N, f p := by
  unfold offspring
  rw [sum_image (inject_children N), sum_product]
  exact sum_le_sum fun p hp ↦ hs p (parent_iff.mp hp).1

theorem balance {N : ℕ} (hN : 129 ≤ N) (hf : ∀ p, 0 ≤ f p)
    (hs : ∀ p, strict p → f p ≤ ∑ a ∈ range 5, f (step a p)) :
    f (3, 2) ≤ ∑ p ∈ boundary N, f p := by
  have hsub : insert (3, 2) (offspring N) ⊆ parents N ∪ boundary N := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hi
    · exact mem_union_left _ (anchor hN)
    by_cases hh : p ∈ parents N
    · exact mem_union_left _ hh
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi, hh⟩)
  have hd : Disjoint (parents N) (boundary N) :=
    disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h').2 h
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hf p)
  rw [sum_insert (outside N), sum_union hd] at hsum
  have hdist := distribute f N hs
  exact le_of_add_le_add_right ((add_le_add_right hdist (f (3, 2))).trans
    (hsum.trans_eq (add_comm _ _)))

end Spine.Lower
