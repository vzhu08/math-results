import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import AstraLive.TrimModel

open Finset

namespace Agreement

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem discarded_le (f g : V → V) (hg : Function.Injective g)
    (w : V → V → ℝ) (hw : ∀ i j, w i j ≤ 1) :
    (∑ i, ∑ j, if dup f g i j then w i j else 0) ≤
      (∑ i ∈ A f g, ∑ j ∈ A f g, w i j) + (Fintype.card V : ℝ) := by
  have row (i : V) :
      (∑ j, if dup f g i j then w i j else 0) ≤
        (if f i = g i then ∑ j ∈ A f g, w i j else 0) + 1 := by
    by_cases hi : f i = g i
    · have he (j : V) : dup f g i j ↔ f j = g j := by
        constructor
        · rintro (h | h)
          · exact h.2
          · exact h.2.trans (hi.symm.trans h.1)
        · exact fun h => Or.inl ⟨hi, h⟩
      simp only [he, if_pos hi, A, Finset.sum_filter]
      exact le_add_of_nonneg_right zero_le_one
    · rw [if_neg hi, zero_add]
      have cross (j : V) (h : dup f g i j) : f i = g j :=
        (Or.resolve_left h (fun ha => hi ha.1)).1
      by_cases hex : ∃ k, dup f g i k
      · obtain ⟨k, hk⟩ := hex
        rw [Finset.sum_eq_single k]
        · rw [if_pos hk]
          exact hw i k
        · intro j _ hj
          exact if_neg (fun h => hj (hg ((cross j h).symm.trans (cross k hk))))
        · simp
      · have hn (j : V) : ¬ dup f g i j := fun h => hex ⟨j, h⟩
        simp [hn]
  calc
    _ ≤ ∑ i, ((if f i = g i then ∑ j ∈ A f g, w i j else 0) + 1) :=
      Finset.sum_le_sum fun i _ => row i
    _ = _ := by
      simp [Finset.sum_add_distrib, A, Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]

theorem trimmed_score (f g : V → V) (_hf : Function.Injective f)
    (hg : Function.Injective g) (w : V → V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) (t c : ℝ)
    (ht : t ≤ ∑ i, ∑ j, w i j)
    (hc : (∑ i ∈ A f g, ∑ j ∈ A f g, w i j) ≤ c) :
    t - c - (Fintype.card V : ℝ) ≤
      ∑ i, ∑ j, if dup f g i j then 0 else w i j := by
  have hd : (∑ i, ∑ j, if dup f g i j then w i j else 0) ≤
      c + (Fintype.card V : ℝ) :=
    (discarded_le f g hg w (fun i j => (hw i j).2)).trans
      (add_le_add hc le_rfl)
  rw [sub_le_iff_le_add, sub_le_iff_le_add, add_assoc,
    add_comm (Fintype.card V : ℝ) c]
  refine ht.trans (le_trans ?_ (add_le_add le_rfl hd))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : dup f g i j <;> simp [h]

end Agreement
