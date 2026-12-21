import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Real Filter
namespace PortField

private theorem roof (t δ : ℝ) (_hd : 0 < δ) (ht : 1 ≤ t) (ht' : 1 ≤ 2*δ*t) :
    log (2*(⌈t⌉₊:ℝ)) ≤ log (2*t) + 2*δ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htwo : (0 : ℝ) < 2 := zero_lt_two
  have hcpos : 0 < (⌈t⌉₊ : ℝ) := ht0.trans_le (Nat.le_ceil t)
  have hceil : (⌈t⌉₊ : ℝ) ≤ exp (2 * δ) * t := by
    calc
      (⌈t⌉₊ : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht0.le).le
      _ ≤ t + 2 * δ * t := add_le_add le_rfl ht'
      _ = (2 * δ + 1) * t := by ring
      _ ≤ exp (2 * δ) * t :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * δ)) ht0.le
  calc
    log (2*(⌈t⌉₊:ℝ)) ≤ log (2 * t * exp (2 * δ)) := by
      apply Real.log_le_log (mul_pos htwo hcpos)
      calc
        2 * (⌈t⌉₊ : ℝ) ≤ 2 * (exp (2 * δ) * t) :=
          mul_le_mul_of_nonneg_left hceil htwo.le
        _ = 2 * t * exp (2 * δ) := by ring
    _ = log (2*t) + 2*δ := by
      rw [Real.log_mul (mul_pos htwo ht0).ne' (Real.exp_pos (2 * δ)).ne',
        Real.log_exp]

private theorem half_log {x : ℝ} (h : 0 < x) : √x = exp (log x/2) := by
  rw [exp_half,exp_log h]

theorem combine (r n t R δ y z : ℝ) (hr : 0 < r) (hn : 0 < n) (hR : 0 < R)
    (hd : 0 < δ) (ht : 1 ≤ t) (ht' : 1 ≤ 2*δ*t) (hn' : π*r ≤ n)
    (h : exp ((log n - log R - log (2*(⌈t⌉₊:ℝ)) - eulerMascheroniConstant)/2 - δ) ≤ y)
    (g : z ≤ n → y * √(π*r*R) ≤ exp δ * z) :
    (1-3*δ)*exp (-eulerMascheroniConstant/2)*√(π*r*n/(2*t)) ≤ z := by
  have ht0 : 0 < t := by linarith
  have hπ := pi_pos
  have first : 1-3*δ ≤ exp (-3*δ) := by linarith only [add_one_le_exp (-3*δ)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right first (exp_pos _).le)
    (sqrt_nonneg _)).trans
  by_cases hz : z ≤ n
  · apply le_of_mul_le_mul_left _ (exp_pos δ)
    apply le_trans _ (g hz)
    apply le_trans _ (mul_le_mul_of_nonneg_right h (sqrt_nonneg _))
    rw [half_log (by positivity),half_log (by positivity)]
    simp only [← exp_add]
    apply exp_le_exp.mpr
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) hn.ne',
      log_mul (by positivity) hR.ne']
    linarith only [roof t δ hd ht ht']
  apply le_trans _ (le_of_not_ge hz)
  have hg : exp (-3*δ) * exp (-eulerMascheroniConstant/2) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    linarith only [hd,one_half_lt_eulerMascheroniConstant]
  apply (mul_le_of_le_one_left (sqrt_nonneg _) hg).trans
  rw [sqrt_le_iff]
  refine ⟨hn.le,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hn' hn.le,
    mul_le_mul_of_nonneg_left ht (sq_nonneg n),sq_nonneg n]

end PortField
end
