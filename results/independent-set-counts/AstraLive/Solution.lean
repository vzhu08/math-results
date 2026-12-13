import AstraLive.Bound
import AstraLive.Transfer
import Mathlib.Analysis.SpecificLimits.Basic

/-! Power bounds for caterpillars and a lower growth exponent for trees. -/

open Finset
namespace Spine
open State

private def multiples (k N : ℕ) : Finset ℕ :=
  (Icc 1 (N / 2^k)).image fun j => 2^k * j

private theorem mem_multiples {m k N : ℕ} (h : m ∈ Icc 1 N) (hd : 2^k ∣ m) :
    m ∈ multiples k N := by
  obtain ⟨j, rfl⟩ := hd
  obtain ⟨hl, hu⟩ := mem_Icc.mp h
  refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
  · by_contra! hz
    have hj : j = 0 := by omega
    simp [hj] at hl
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mpr
    rwa [mul_comm]

private theorem multiple_bound (k N : ℕ) : 2^k * (multiples k N).card ≤ N := by
  apply le_trans (Nat.mul_le_mul_left _ card_image_le)
  rw [Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  exact Nat.div_mul_le_self _ _

private theorem cover (k N : ℕ) :
    values N ⊆ multiples k N ∪ (Icc 1 (2^(19000*k)) ∪ reach k N initial) := by
  classical
  intro m hm
  obtain ⟨hi, l, hl⟩ := mem_filter.mp hm
  obtain ⟨hp, hu⟩ := mem_Icc.mp hi
  simp only [mem_union]
  by_cases hd : 2^k ∣ m
  · exact Or.inl (mem_multiples hi hd)
  right
  by_cases hs : m ≤ 2^(19000*k)
  · exact Or.inl (mem_Icc.mpr ⟨hp, hs⟩)
  exact Or.inr (mem_filter.mpr ⟨hi, ⟨hu, lt_of_not_ge hs, hd⟩, l.reverse,
    (count_walk l).trans hl⟩)

theorem sparsity (k N : ℕ) (hN : 2 ^ (19001 * k) ≤ N) :
    2 ^ k * (values N).card ≤ 4002 * N := by
  have hu := (card_le_card (cover k N)).trans (card_union_le _ _)
  have hc := Nat.mul_le_mul_left (2^k) (hu.trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [Nat.card_Icc, Nat.add_sub_cancel, mul_add, mul_add, ← pow_add,
    show k + 19000*k = 19001*k by omega] at hc
  have hm := multiple_bound k N
  have hi := interior k N
  omega

theorem density_zero :
    Filter.Tendsto (fun N : ℕ => ((values N).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/4002 by positivity)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  refine ⟨2^(19001*k), fun N hN ↦ ?_⟩
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hb : (2:ℝ)^k * (values N).card ≤ 4002*N := by exact_mod_cast sparsity k N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (4002:ℝ) / 2^k := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
      exact hb
    _ < ε := by
      rw [inv_pow, lt_div_iff₀ (by norm_num : (0:ℝ) < 4002)] at hk
      rwa [div_eq_mul_inv, mul_comm]

end Spine
