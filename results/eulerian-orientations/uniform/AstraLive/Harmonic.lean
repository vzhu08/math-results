import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Real Filter
namespace PortHarmonic

theorem plain (L B : ℕ) (h : L ≤ B) :
    (log ((B:ℝ)+1) - log ((L:ℝ)+1)) / 2 ≤
      ∑ j ∈ Ico (L+1) (B+1), (1:ℝ)^j / (2 * (j:ℝ)) := by
  induction B, h using Nat.le_induction with
  | base => simp
  | succ B h ih =>
    have hs : L + 1 ≤ B + 1 := Nat.succ_le_succ h
    rw [Finset.sum_Ico_succ_top hs]
    have h₁ : 0 < (B : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg B) zero_lt_one
    have h₂ : 0 < (B : ℝ) + 1 + 1 := add_pos h₁ zero_lt_one
    have hlog := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
    rw [Real.log_div h₂.ne' h₁.ne', add_div, div_self h₁.ne',
      add_sub_cancel_left] at hlog
    simp only [Nat.cast_succ, one_pow] at ih ⊢
    rw [mul_comm (2 : ℝ) ((B : ℝ) + 1), ← div_div]
    linarith only [ih, hlog]


private theorem log_tail (z : ℝ) (hz : 0 < z) (hz' : z < 1) (B : ℕ) :
    -log (1-z) ≤ (∑ j ∈ range B, z^(j+1) / ((j:ℝ)+1)) +
      (1-z)⁻¹ / ((B:ℝ)+1) := by
  have hh := hasSum_pow_div_log_of_abs_lt_one (x := z) (by rwa [abs_of_pos hz])
  refine le_of_tendsto hh.tendsto_sum_nat ?_
  refine eventually_atTop.2 ⟨B, fun n hn => ?_⟩
  rw [← sum_range_add_sum_Ico (fun j : ℕ => z^(j+1) / ((j:ℝ)+1)) hn]
  refine add_le_add le_rfl ?_
  have geo := hasSum_geometric_of_lt_one hz.le hz'
  have sub : (∑ i ∈ Ico B n, z^i) ≤ (1-z)⁻¹ :=
    geo.tsum_eq ▸ geo.summable.sum_le_tsum (Ico B n) (fun _ _ => by positivity)
  refine le_trans ?_ (div_le_div_of_nonneg_right sub (by positivity : 0 ≤ (B:ℝ)+1))
  simp_rw [div_eq_mul_inv]
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_Ico.mp hj).1
  apply mul_le_mul (pow_le_pow_of_le_one hz.le hz'.le (Nat.le_succ j)) _ (by positivity)
    (by positivity)
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by gcongr)

private theorem upper_head (z : ℝ) (hz : 0 < z) (hz' : z < 1) (L : ℕ) :
    (∑ j ∈ range L, z^(j+1) / ((j:ℝ)+1)) ≤ log ((L:ℝ)+1) + eulerMascheroniConstant := by
  have cut : (harmonic L : ℝ) ≤ log ((L:ℝ)+1) + eulerMascheroniConstant := by
    have h := eulerMascheroniSeq_lt_eulerMascheroniConstant L
    unfold eulerMascheroniSeq at h
    linarith
  refine le_trans ?_ cut
  unfold harmonic
  push_cast
  apply sum_le_sum
  intro j _
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz.le hz'.le)

theorem damped (L B : ℕ) (h : L ≤ B) (u : ℝ) (hu : 0 < u) :
    (-log u - log ((L:ℝ)+1) - eulerMascheroniConstant -
      (1+u)/(u*((B:ℝ)+1))) / 2 ≤
    ∑ j ∈ Ico (L+1) (B+1), (exp (-u))^j / (2 * (j:ℝ)) := by
  let z := exp (-u)
  have hz : 0 < z := exp_pos _
  have hz' : z < 1 := exp_lt_one_iff.mpr (by linarith)
  have lz : log (1-z) ≤ log u := log_le_log (by linarith) (by
    unfold z
    linarith [add_one_le_exp (-u)])
  have inv : (1-z)⁻¹ ≤ (1+u)/u := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-z),mul_comm,← mul_div_assoc,
      le_div_iff₀ hu]
    have h1 : z * (u+1) ≤ 1 := by
      unfold z
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      exact add_one_le_exp _
    linarith
  have err := div_le_div_of_nonneg_right inv (by positivity : 0 ≤ (B:ℝ)+1)
  rw [show (1+u)/u / ((B:ℝ)+1) = (1+u)/(u*((B:ℝ)+1)) by field_simp] at err
  have hsum := log_tail z hz hz' B
  rw [← sum_range_add_sum_Ico _ h] at hsum
  have shift : (∑ j ∈ Ico L B, z^(j+1) / ((j:ℝ)+1)) =
      2 * ∑ j ∈ Ico (L+1) (B+1), z^j / (2 * (j:ℝ)) := by
    rw [mul_sum]
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Ico] at hi ⊢
      omega
    · intro i _ j _ he
      omega
    · intro j hj
      simp only [mem_Ico] at hj
      exact ⟨j-1,mem_Ico.mpr (by omega),by omega⟩
    · intro i _
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
  rw [shift] at hsum
  change _ ≤ ∑ j ∈ Ico (L+1) (B+1), z^j / (2 * (j:ℝ))
  linarith only [hsum,lz,err,upper_head z hz hz' L]

end PortHarmonic
