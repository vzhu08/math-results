import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators Classical

theorem OrbitWidth.blocked
    {X I : Type*} [Fintype X] [Fintype I]
    (B R : Finset X) (E : Finset I) (r : ℕ) (hr : 0 < r)
    (exc : E.card ≤ r) (last : R.card ≤ 1)
    (P : X → I → ℝ) (nonneg : ∀ x i, 0 ≤ P x i)
    (hit : ∀ x ∈ B, x ∉ R → 1 ≤ ∑ i, P x i)
    (small : ∀ x ∈ B, x ∉ R →
      (∑ i ∈ Finset.univ \ E, P x i) < 1 / 2)
    (total : ∀ i ∈ E, ∑ x, P x i ≤ 1) :
    B.card ≤ 2 * r := by
  classical
  have hb : B.card ≤ (B \ R).card + R.card := Finset.card_le_card_sdiff_add_card
  by_cases hz : (B \ R).Nonempty
  · have hhalf : ((B \ R).card : ℝ) * (1/2) < (r : ℝ) := by
      calc
        _ = ∑ _x ∈ B \ R, (1/2 : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ < ∑ x ∈ B \ R, ∑ i ∈ E, P x i := by
          apply Finset.sum_lt_sum_of_nonempty hz
          intro x hx
          obtain ⟨hx₁,hx₂⟩ := Finset.mem_sdiff.mp hx
          have h := hit x hx₁ hx₂
          rw [← Finset.sum_sdiff (Finset.subset_univ E)] at h
          linarith only [h,small x hx₁ hx₂]
        _ = ∑ i ∈ E, ∑ x ∈ B \ R, P x i := Finset.sum_comm
        _ ≤ ∑ _i ∈ E, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => nonneg x i)).trans (total i hi)
        _ = (E.card : ℝ) := by simp
        _ ≤ r := Nat.cast_le.mpr exc
    have hlt : (B \ R).card < 2 * r := by
      have hr' : ((B \ R).card : ℝ) < 2 * (r : ℝ) := by linarith only [hhalf]
      exact_mod_cast hr'
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hz,Finset.card_empty] at hb
    omega
