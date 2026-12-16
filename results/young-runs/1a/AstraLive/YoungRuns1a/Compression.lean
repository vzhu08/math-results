import AstraLive.YoungRuns1a.WalkKernel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

namespace YoungRuns1a

variable {R : Type*} [NormedRing R] [CompleteSpace R] {T : R}

omit [CompleteSpace R] in
theorem den_remainder_lt (h : ‖T‖ ≤ 1 / 2) : ‖T - T * T‖ < 1 := by
  refine (norm_sub_le _ _).trans_lt ?_
  nlinarith [norm_mul_le T T, norm_nonneg T]

theorem den_unit_closed (h : ‖T‖ ≤ 1 / 2) : IsUnit (runDen T) := by
  refine ⟨Units.oneSub _ (den_remainder_lt h), ?_⟩
  change 1 - (T - T * T) = _
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  rfl

theorem runWeight_sum (h : ‖T‖ ≤ 1 / 2) :
    HasSum (fun k : ℕ => (T - T * T)^k * T^2) (runWeight T) := by
  let W := T - T * T
  have hs := (summable_geometric_of_norm_lt_one (den_remainder_lt h)).hasSum
  have hi : runDen T * (∑' k : ℕ, W^k) = 1 := by
    have ha := (hasSum_nat_add_iff' (f := fun k : ℕ => W^k) 1).mpr hs
    have he := ha.unique ((hs.mul_left W).congr_fun (fun k => pow_succ' W k))
    simp only [Finset.sum_range_one, pow_zero] at he
    rw [show runDen T = 1 - W by unfold W runDen; rw [sub_sub_eq_add_sub, add_sub_right_comm],
      sub_mul, one_mul, ← he, sub_sub_cancel]
  have he : (∑' k : ℕ, W^k) = Ring.inverse (runDen T) := by
    calc
      _ = Ring.inverse (runDen T) * (runDen T * (∑' k : ℕ, W^k)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (den_unit_closed h), one_mul]
      _ = _ := by rw [hi, mul_one]
  unfold runWeight
  rw [← he, pow_two]
  exact hs.mul_right (T * T)

/-- The rational weight commutes with any compression preserving all
positive powers. No condition on the constant coefficient is needed. -/
theorem runWeight_compression {P S : R} (hT : ‖T‖ ≤ 1 / 2) (hS : ‖S‖ ≤ 1 / 2)
    (hp : ∀ n : ℕ, 0 < n → P * T^n * P = S^n) :
    P * runWeight T * P = runWeight S := by
  have he (k n : ℕ) (hn : 0 < n) :
      P * ((T - T * T)^k * T^n) * P = (S - S * S)^k * S^n := by
    induction k generalizing n with
    | zero => simpa using hp n hn
    | succ k ih =>
      have expand (X : R) : (X - X * X)^(k+1) * X^n =
          (X - X * X)^k * X^(n+1) - (X - X * X)^k * X^(n+2) := by
        rw [pow_succ, mul_assoc, sub_mul, mul_assoc, pow_succ' X (n+1), pow_succ' X n,
          mul_sub]
      rw [expand, expand, mul_sub, sub_mul, ih _ (by omega), ih _ (by omega)]
  exact (((runWeight_sum hT).mul_left P).mul_right P).unique
    ((runWeight_sum hS).congr_fun (fun k => he k 2 (by decide)))

end YoungRuns1a
