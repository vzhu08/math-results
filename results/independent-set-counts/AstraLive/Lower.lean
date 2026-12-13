import AstraLive.Balance
import AstraLive.Growth

/-! A quantitative lower bound using nonempty caterpillars with at most
four attached leaves at each spine vertex. -/

open Finset
namespace Spine
namespace Lower

private noncomputable def mass (p : ℕ × ℕ) := H (D p)

private theorem propagate (p : ℕ × ℕ) (h : strict p) :
    mass p ≤ ∑ a ∈ range 5, mass (step a p) := by
  have ht : 0 < p.1 := Nat.zero_lt_of_lt h.1
  have h0 := spread p.1 p.2 (by exact_mod_cast ht) (by exact_mod_cast h.1.le)
    (by exact_mod_cast h.2.le)
  norm_num [sum_range_succ, mass, step, D]
  convert h0 using 1
  ring_nf

private theorem mass_bound {N : ℕ} (hN : 129 ≤ N) :
    H 43 ≤ ((restricted N).card : ℝ)^2 * H ((N : ℝ)/3) := by
  have hpos : 0 < (N : ℝ)/3 := by
    have : 0 < N := by omega
    positivity
  have hnonneg : ∀ p, 0 ≤ mass p := fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hm : ∀ p ∈ boundary N, mass p ≤ H ((N : ℝ)/3) := by
    intro p hp
    apply Real.rpow_le_rpow_of_nonpos hpos _ (by norm_num)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3), mul_comm]
    exact_mod_cast (at_boundary hp).le
  calc
    H 43 = mass (3, 2) := by norm_num [mass, D]
    _ ≤ _ := balance mass hN hnonneg propagate
    _ ≤ _ := sum_le_card_nsmul _ _ _ hm
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast boundary_card N)
        (Real.rpow_nonneg hpos.le _)

private theorem to_integer {a n : ℝ} (hn : 0 < n)
    (h : H 43 ≤ a^2 * H (n/3)) : n^13 ≤ 129^13 * a^20 := by
  have hp := pow_le_pow_left₀ (show 0 ≤ H 43 from Real.rpow_nonneg (by norm_num) _) h 10
  rw [mul_pow, H_pow (by norm_num : (0:ℝ) < 43), H_pow (by positivity : 0 < n/3),
    ← pow_mul, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, div_pow, div_le_iff₀ (by positivity)] at hp
  exact hp.trans_eq (by ring)

theorem subset (N : ℕ) : restricted N ⊆ values N := by
  classical
  intro m hm
  obtain ⟨hi, l, _, hl⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hi, l, hl⟩

end Lower

theorem restricted_abundance (N : ℕ) (hN : 129 ≤ N) :
    N ^ 13 ≤ 129 ^ 13 * (restricted N).card ^ 20 := by
  have hn : 0 < N := by omega
  exact_mod_cast Lower.to_integer (by exact_mod_cast hn : (0:ℝ) < N) (Lower.mass_bound hN)

theorem abundance (N : ℕ) : N ^ 13 ≤ 129 ^ 13 * (values N).card ^ 20 := by
  classical
  by_cases h : 129 ≤ N
  · exact (restricted_abundance N h).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_le_card (Lower.subset N)) _))
  by_cases hz : N = 0
  · simp [hz]
  have h1 : 1 ∈ values N := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, [], congrArg Prod.fst pair_nil⟩
  have hc : 0 < (values N).card := card_pos.mpr ⟨_, h1⟩
  exact (Nat.pow_le_pow_left (le_of_not_ge h) 13).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

end Spine
