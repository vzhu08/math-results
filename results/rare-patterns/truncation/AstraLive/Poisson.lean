import AstraLive.Clip
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Real Filter Topology
namespace SparseHits

theorem series (t : ℝ) :
    HasSum (fun k : ℕ => t^k / (k.factorial:ℝ)) (exp t) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable t).hasSum

private theorem poi_sum (t : ℝ) : HasSum (poi t) 1 := by
  have h := (series t).mul_left (exp (-t))
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  exact h

private theorem next (t : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * poi t (k+1) = t * poi t k := by
  rw [poi, poi, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have h : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  field_simp

private theorem mean (t : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ) * poi t k) t := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one, next]
  simpa only [mul_one] using (poi_sum t).mul_left t

private theorem second (t : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ)^2 * poi t k) (t^2 + t) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
  convert ((mean t).mul_left t).add ((poi_sum t).mul_left t) using 1
  · ext k
    rw [sq, mul_assoc, next]
    ring
  · ring

private theorem clip_le {t : ℝ} (ht : 0 ≤ t) (K p : ℕ) (m : ℝ)
    (h : HasSum (fun k : ℕ => (k:ℝ)^p * poi t k) m) :
    clip (poi t) K p ≤ m := by
  have lim := (h.sub ((poi_sum t).mul_left ((K:ℝ)^p))).tendsto_sum_nat
  rw [mul_one] at lim
  rw [clip, add_comm, ← le_sub_iff_add_le]
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop K] with n hn
  simp only [sub_mul]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
  intro k _ hk
  have hK : (K:ℝ) ≤ k := by exact_mod_cast le_of_not_gt (mt mem_range.mpr hk)
  apply sub_nonneg.mpr
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK p)
    (by unfold poi; positivity)

theorem clip_moments {t : ℝ} (ht : 0 ≤ t) (K : ℕ) :
    clip (poi t) K 1 ≤ t ∧ clip (poi t) K 2 ≤ t^2 + t :=
  ⟨clip_le ht K 1 _ (by simpa only [pow_one] using mean t), clip_le ht K 2 _ (second t)⟩

theorem clip_lim {f : ℕ → ℕ → ℝ} {t : ℝ}
    (h : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (poi t k))) (K p : ℕ) :
    Tendsto (fun n => clip (f n) K p) atTop (𝓝 (clip (poi t) K p)) := by
  unfold clip
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun k _ => (h k).const_mul _)

end SparseHits
