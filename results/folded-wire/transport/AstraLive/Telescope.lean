import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open Finset

namespace FoldedWire

private lemma total_diff {s : ℕ} (f : Fin (s+1) → ℝ) :
    (∑ i : Fin s, (f i.succ - f i.castSucc)) = f (Fin.last s) - f 0 := by
  rw [sum_sub_distrib]
  linarith only [(Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)]

/-- Clamp the argument to the given interval. The increments outside vanish. -/
private lemma interval_diff {s : ℕ} (z : Fin (s+1) → ℝ) {a b : Fin (s+1)} (hab : a ≤ b) :
    (∑ i : Fin s, if a.val ≤ i.val ∧ i.val < b.val then
      z i.succ - z i.castSucc else 0) = z b - z a := by
  let f := fun t => z (min (max t a) b)
  calc
    _ = ∑ i : Fin s, (f i.succ - f i.castSucc) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases ha : a.val ≤ i.val
      · have hai : a ≤ i.castSucc := ha
        have has : a ≤ i.succ := Nat.le.step ha
        by_cases hb : i.val < b.val
        · have hbs : i.succ ≤ b := hb
          have hbi : i.castSucc ≤ b := hb.le
          simp [f, ha, hb, max_eq_left hai, max_eq_left has,
            min_eq_left hbs, min_eq_left hbi]
        · have hbs : b ≤ i.succ := Nat.le.step (Nat.le_of_not_lt hb)
          have hbi : b ≤ i.castSucc := Nat.le_of_not_lt hb
          simp [f, hb, max_eq_left hai, max_eq_left has,
            min_eq_right hbs, min_eq_right hbi]
      · have hai : i.castSucc ≤ a := (Nat.lt_of_not_ge ha).le
        have has : i.succ ≤ a := Nat.lt_of_not_ge ha
        simp [f, ha, max_eq_right hai, max_eq_right has]
    _ = _ := by
      rw [total_diff]
      have hb : b ≤ Fin.last s := Fin.le_last b
      simp [f, max_eq_left (hab.trans hb), min_eq_right hb, min_eq_left hab]

private lemma sum_cuts {s : ℕ} (z : Fin (s+1) → ℝ) {D : Type*} [Fintype D]
    (a b : D → Fin (s+1)) (hab : ∀ e, a e ≤ b e) (A : D → ℝ) :
    (∑ i : Fin s, (z i.succ - z i.castSucc) *
      ∑ e, if (a e).val ≤ i.val ∧ i.val < (b e).val then A e else 0) =
      ∑ e, (z (b e) - z (a e)) * A e := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← interval_diff z (hab e), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

end FoldedWire

theorem FoldedWire.telescope
    {E W : Type*} [Fintype E] [Fintype W]
    (s : ℕ) (z : Fin (s+1) → ℝ) (hz : Monotone z)
    (a b : E → Fin (s+1)) (p q : W → Fin (s+1))
    (ab : ∀ e, a e ≤ b e) (pq : ∀ w, p w ≤ q w)
    (A : E → ℝ) (B : W → ℝ) (loss : ℝ)
    (cuts : ∀ i : Fin s,
        (∑ e, if (a e).val ≤ i.val ∧ i.val < (b e).val then A e else 0) ≤
          loss + ∑ w, if (p w).val ≤ i.val ∧ i.val < (q w).val then B w else 0) :
    (∑ e, (z (b e) - z (a e)) * A e) ≤
      (z (Fin.last s) - z 0) * loss + ∑ w, (z (q w) - z (p w)) * B w := by
  have hstep (i : Fin s) : 0 ≤ z i.succ - z i.castSucc :=
    sub_nonneg.mpr (hz (show i.castSucc ≤ i.succ from Nat.le_succ i.val))
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (cuts i) (hstep i)
  simp_rw [mul_add] at h
  rw [FoldedWire.sum_cuts z a b ab A, sum_add_distrib, ← sum_mul,
    FoldedWire.total_diff, FoldedWire.sum_cuts z p q pq B] at h
  exact h
