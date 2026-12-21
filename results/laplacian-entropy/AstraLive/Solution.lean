import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AstraLive

theorem leaf_gain (x l a b c d e q : ℝ) (hx : 0 < x) (hl : 0 < l)
    (ha : l ≤ a) (hb : l ≤ b) (hc : l ≤ c) (hd : l ≤ d) (he : l ≤ e)
    (hab : l + d ≤ a + b) (hdc : l + e ≤ d + c) (hq : c ≤ q) :
    l*l*e / (1 + x*(l+l+e)) ≤ a*b*q / (1 + x*(a+b+q)) := by
  have gain (u v w z t : ℝ) (hu : l ≤ u) (hv : l ≤ v)
      (hw : l ≤ w) (hz : 0 < z) (hzt : z ≤ t) (hs : l + w ≤ u + v) :
      l*w*z / (1 + x*(l+w+z)) ≤ u*v*t / (1 + x*(u+v+t)) := by
    have hu0 : 0 < u := lt_of_lt_of_le hl hu
    have hv0 : 0 < v := lt_of_lt_of_le hl hv
    have hw0 : 0 < w := lt_of_lt_of_le hl hw
    have ht0 : 0 < t := lt_of_lt_of_le hz hzt
    have hL : 0 < 1 + x*(l+w+z) := by positivity
    have hR : 0 < 1 + x*(u+v+t) := by positivity
    have h₁ : 0 ≤ (u-l)*(v-l) :=
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
    have h₂ : 0 ≤ l*(u+v-(l+w)) :=
      mul_nonneg hl.le (sub_nonneg.mpr hs)
    have h₃ : 0 ≤ l*w*(t-z) :=
      mul_nonneg (mul_nonneg hl.le hw0.le) (sub_nonneg.mpr hzt)
    apply (div_le_div_iff₀ hL hR).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ t * ((u-l)*(v-l)*(1+x*(l+w+z)) +
          l*(u+v-(l+w))*(1+x*(l+z))) +
          l*w*(t-z)*(1+x*(u+v)) := by
        exact add_nonneg
          (mul_nonneg ht0.le
            (add_nonneg (mul_nonneg h₁ hL.le)
              (mul_nonneg h₂ (by positivity))))
          (mul_nonneg h₃ (by positivity))
      _ = u*v*t*(1+x*(l+w+z)) - l*w*z*(1+x*(u+v+t)) := by ring
  calc
    l*l*e / (1 + x*(l+l+e)) = l*e*l / (1 + x*(l+e+l)) := by
      rw [mul_right_comm l l e, add_right_comm l l e]
    _ ≤ d*c*l / (1 + x*(d+c+l)) :=
      gain d c e l l hd hc he hl le_rfl hdc
    _ = l*d*c / (1 + x*(l+d+c)) := by
      rw [mul_comm (d*c) l, ← mul_assoc l d c,
          add_comm (d+c) l, ← add_assoc l d c]
    _ ≤ a*b*q / (1 + x*(a+b+q)) :=
      gain a b d c q ha hb hd (lt_of_lt_of_le hl hc) hq hab

theorem degree_slack (N s D U A : ℝ) (hn : 2 ≤ N) (hs : 1 ≤ s)
    (hm : U ≤ D * (N - 1 + 2*s))
    (hc : N*U ≤ N*((N-1)^2 + (N-1)*s) + 2*s^2)
    (ha : 2*A ≤ 2*(N+s + (N-1+2*s)) + (N-1+2*s)^2 + U) :
    6*N*A + N*(N-1+2*s)*(N-1+2*s-D) ≤ 6*(N+s)^3 := by
  have hN : 0 ≤ N := by linarith only [hn]
  have hr : 0 ≤ N + 3*s - 2 := by linarith only [hn, hs]
  apply sub_nonneg.mp
  calc
    0 ≤ 3*N * (2*(N+s + (N-1+2*s)) + (N-1+2*s)^2 + U - 2*A)
        + N * (D * (N-1+2*s) - U)
        + 2 * (N*((N-1)^2 + (N-1)*s) + 2*s^2 - N*U)
        + 2*s^2 * (N + 3*s - 2) := by
          refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
          · exact mul_nonneg (by positivity) (sub_nonneg.mpr ha)
          · exact mul_nonneg hN (sub_nonneg.mpr hm)
          · exact mul_nonneg (by positivity) (sub_nonneg.mpr hc)
          · exact mul_nonneg (by positivity) hr
    _ = 6*(N+s)^3 - (6*N*A + N*(N-1+2*s)*(N-1+2*s-D)) := by
          ring

end AstraLive
