import AstraLive.OddRunKernel
import Mathlib.Tactic.Ring

namespace YoungRuns

variable (K : Type*) [Field K]

private theorem allowed_den_mul :
    allowedOddRuns K * (1 - PowerSeries.X ^ 2) = PowerSeries.X := by
  ext n
  simp only [mul_sub, mul_one, map_sub, allowedOddRuns, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul_X_pow']
  rw [← pow_one (PowerSeries.X : PowerSeries K), PowerSeries.coeff_X_pow]
  by_cases h : 2 ≤ n
  · have hpar : (n - 2) % 2 = n % 2 := by omega
    rw [ite_eq_left h, hpar, sub_self, ite_eq_right (by omega)]
  · have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl <;> simp

private theorem denom_cancel :
    (1 + PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries K) *
      (1 + PowerSeries.X - PowerSeries.X ^ 2)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- A consecutive block of signed factors has the ordinary allowed run series.
This is the formal series identity `f (1-r) = r` for the H kernel. -/
theorem allowed_odd_runs_recombine :
    allowedOddRuns K * (1 - signedOddRuns K) = signedOddRuns K := by
  let D : PowerSeries K := 1 + PowerSeries.X - PowerSeries.X ^ 2
  have hcancel : D * D⁻¹ = 1 := denom_cancel K
  have hcomp : (1 : PowerSeries K) - PowerSeries.X * D⁻¹ =
      (1 - PowerSeries.X ^ 2) * D⁻¹ := by
    calc
      _ = D * D⁻¹ - PowerSeries.X * D⁻¹ :=
        congrArg (· - PowerSeries.X * D⁻¹) hcancel.symm
      _ = _ := by dsimp [D]; ring
  change allowedOddRuns K * (1 - PowerSeries.X * D⁻¹) = PowerSeries.X * D⁻¹
  rw [hcomp, ← mul_assoc, allowed_den_mul]

end YoungRuns
