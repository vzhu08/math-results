import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace AstraLive

theorem quartic_gain (n : ℝ) (hn : 4 ≤ n) :
    1 / n^2 <
    6*(3*n^2+3*n-1) / (5*n*(n+1)*(2*n+1)) -
    6*(3*(n+1)^2+3*(n+1)-1) / (5*(n+1)*(n+2)*(2*n+3)) := by
  have hn0 : 0 < n := by linarith
  have hz : 0 ≤ n - 4 := sub_nonneg.mpr hn
  have h :
      6*(3*n^2+3*n-1) / (5*n*(n+1)*(2*n+1)) -
      6*(3*(n+1)^2+3*(n+1)-1) / (5*(n+1)*(n+2)*(2*n+3)) -
      1 / n^2 =
      (16*(n-4)^4 + 264*(n-4)^3 + 1493*(n-4)^2 +
       3207*(n-4) + 1710) /
      (5*n^2*(n+1)*(n+2)*(2*n+1)*(2*n+3)) := by
    field_simp <;> ring
  apply sub_pos.mp
  rw [h]
  positivity

end AstraLive
