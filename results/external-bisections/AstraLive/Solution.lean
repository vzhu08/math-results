import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AstraLive

theorem row_reject (T K s b k C D u : ℝ)
    (ht : 3 ≤ T) (hk : 0 < K) (hn : 0 ≤ k + C)
    (hg : 3*K*(s-b) > K*(k+C) + 3*D)
    (hbal : K*|u| ≤ T) (hd : 0 ≤ D)
    (h : s*T ≤ b*T + k + C + D*|u|) : False := by
  have hT : 0 < T := by linarith only [ht]
  have hrow : (s - b) * T ≤ (k + C) + D * |u| := by
    rw [sub_mul]
    linarith only [h]
  have hK : 0 ≤ 3 * K := by positivity
  have hD : 0 ≤ 3 * D := by positivity
  refine (not_le_of_gt (mul_lt_mul_of_pos_right hg hT)) ?_
  calc
    3 * K * (s - b) * T = 3 * K * ((s - b) * T) := by ring
    _ ≤ 3 * K * ((k + C) + D * |u|) :=
      mul_le_mul_of_nonneg_left hrow hK
    _ = K * (k + C) * 3 + 3 * D * (K * |u|) := by ring
    _ ≤ K * (k + C) * T + 3 * D * T :=
      add_le_add (mul_le_mul_of_nonneg_left ht (mul_nonneg hk.le hn))
        (mul_le_mul_of_nonneg_left hbal hD)
    _ = (K * (k + C) + 3 * D) * T := by ring

end AstraLive
