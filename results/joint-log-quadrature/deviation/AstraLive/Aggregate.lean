import AstraLive.Boxes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range

open Finset
namespace LogMoment.Deviation

structure Totals where
  sum : Box
  diff : Box
  prod : Box

def accumulate (rows : ℕ → Box × Box) : ℕ → Totals
  | 0 => ⟨Box.exactInt 0, Box.exactInt 0, Box.exactInt 0⟩
  | n+1 =>
    let a := accumulate rows n
    let r := rows n
    ⟨a.sum.add r.1, a.diff.add r.2, a.prod.add (r.1.mul r.2)⟩

def passes (rows : ℕ → Box × Box) (N : ℕ) : Bool :=
  let a := accumulate rows N
  decide (0 < (((Box.exactInt N).mul a.prod).add (a.sum.mul a.diff).neg).lo)

private theorem totals_hold (rows : ℕ → Box × Box) (N : ℕ) (f g : ℕ → ℝ)
    (hs : ∀ i < N, (rows i).1.Holds (f i) ∧ (rows i).2.Holds (g i)) :
    (accumulate rows N).sum.Holds (∑ i ∈ range N, f i) ∧
    (accumulate rows N).diff.Holds (∑ i ∈ range N, g i) ∧
    (accumulate rows N).prod.Holds (∑ i ∈ range N, f i * g i) := by
  induction N with
  | zero =>
    have hz : (Box.exactInt 0).Holds 0 := by simpa using Box.int_holds 0
    simp only [accumulate, range_zero, sum_empty]
    exact ⟨hz, hz, hz⟩
  | succ n ih =>
    obtain ⟨hf, hg, hfg⟩ := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    obtain ⟨ha, hb⟩ := hs n (Nat.lt_succ_self n)
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    exact ⟨hf.plus ha, hg.plus hb, hfg.plus (ha.times hb)⟩

private theorem passes_sound (rows : ℕ → Box × Box) (N : ℕ) (f g : ℕ → ℝ)
    (hs : ∀ i < N, (rows i).1.Holds (f i) ∧ (rows i).2.Holds (g i))
    (hp : passes rows N = true) :
    0 < (N : ℝ) * (∑ i ∈ range N, f i * g i) -
      (∑ i ∈ range N, f i) * (∑ i ∈ range N, g i) := by
  obtain ⟨hf, hg, hfg⟩ := totals_hold rows N f g hs
  have hn : (Box.exactInt N).Holds (N : ℝ) := by simpa using Box.int_holds N
  have h := (hn.times hfg).plus (hf.times hg).negate
  unfold passes at hp
  have hl := of_decide_eq_true hp
  rw [sub_eq_add_neg]
  exact pos_of_mul_pos_left ((Int.cast_pos.mpr hl).trans_le h.1) Box.unit_pos.le

/-- The ordered sum includes both orientations of each pair. -/
private theorem pair_sum (N : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, (f i - f j) * (g i - g j)) =
      2 * ((N : ℝ) * (∑ i ∈ range N, f i * g i) -
        (∑ i ∈ range N, f i) * (∑ i ∈ range N, g i)) := by
  have expand (i j : ℕ) : (f i - f j) * (g i - g j) =
      f i * g i + f j * g j - f i * g j - f j * g i := by ring
  simp only [expand, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

theorem compare_scores (rows : ℕ → Box × Box) (N : ℕ) (r s : ℕ → ℝ)
    (hs : ∀ i < N, (rows i).1.Holds (r i + s i - 2) ∧
      (rows i).2.Holds (r i - s i))
    (hp : passes rows N = true) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (s i - s j)^2) <
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (r i - r j)^2) := by
  let f := fun i => r i + s i - 2
  let g := fun i => r i - s i
  apply sub_pos.mp
  have h : (∑ i ∈ range N, ∑ j ∈ range N, (r i - r j)^2) -
      (∑ i ∈ range N, ∑ j ∈ range N, (s i - s j)^2) =
      ∑ i ∈ range N, ∑ j ∈ range N, (f i - f j) * (g i - g j) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [f, g]
    ring
  rw [h, pair_sum]
  exact mul_pos (by norm_num) (passes_sound rows N f g hs hp)

end LogMoment.Deviation
