import AstraLive.Poisson
import Mathlib.Tactic.LinearCombination

open Finset Real Filter Topology
namespace SparseHits

theorem from_recurrence {α : Type} {F : Filter α} (P : α → ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hpartial : ∀ a N, (∑ k ∈ range N, P a k) ≤ 1)
    (hlow : ∀ b < exp (-t), ∀ᶠ a in F, b < P a 0)
    (hrec : ∀ k : ℕ, Tendsto (fun a => ((k:ℝ)+1)*P a (k+1) - t*P a k) F (𝓝 0)) :
    ∀ k : ℕ, Tendsto (fun a => P a k) F (𝓝 (poi t k)) := by
  let c (k : ℕ) := t^k / (k.factorial:ℝ)
  have err (k : ℕ) : Tendsto (fun a => P a k - c k * P a 0) F (𝓝 0) := by
    induction k with
    | zero => simpa [c] using (tendsto_const_nhds (x := (0:ℝ)) (f := F))
    | succ k ih =>
      have scale : ((k:ℝ)+1) * c (k+1) = t * c k := by
        unfold c
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hk : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
        field_simp
      have h := ((hrec k).add (ih.const_mul t)).div_const ((k:ℝ)+1)
      rw [mul_zero, add_zero, zero_div] at h
      refine h.congr' (Eventually.of_forall fun a => ?_)
      dsimp
      rw [div_eq_iff (by positivity : (k:ℝ)+1 ≠ 0)]
      linear_combination P a 0 * scale
  have base : Tendsto (fun a => P a 0) F (𝓝 (exp (-t))) := by
    refine tendsto_order.mpr ⟨hlow, ?_⟩
    intro b hb
    have big : 1 < exp t * b := by
      simpa only [← exp_add, add_neg_cancel, exp_zero] using
        mul_lt_mul_of_pos_left hb (exp_pos t)
    obtain ⟨N, hN⟩ := ((((series t).tendsto_sum_nat).mul_const b).eventually_const_lt big).exists
    let S := ∑ k ∈ range N, c k
    have hS : 0 ≤ S := sum_nonneg fun _ _ => by unfold c; positivity
    have lim := tendsto_finsetSum (range N) (fun k _ => err k)
    simp only [sum_sub_distrib, ← sum_mul, sum_const_zero] at lim
    change 1 < S * b at hN
    filter_upwards [lim.eventually_const_lt (show 1-S*b < 0 by linarith)] with a ha
    by_contra! h
    change 1 - S*b < (∑ k ∈ range N, P a k) - S * P a 0 at ha
    linarith only [ha,hpartial a N,mul_le_mul_of_nonneg_left h hS]
  intro k
  have fin := (err k).add (base.const_mul (c k))
  rw [zero_add, mul_comm (c k)] at fin
  exact fin.congr' (Eventually.of_forall fun a => sub_add_cancel _ _)

end SparseHits
