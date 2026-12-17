import AstraLive.Defs

noncomputable section
namespace Plane

def hinge (x : ℝ) := max 0 x

theorem bit_hinges (t : ℝ) :
  min 1 (min |t| |t-1|) =
    1 - hinge (t+1) + 2*hinge t - hinge (2*t-1) + 2*hinge (t-1) - hinge (t-2) := by
  unfold hinge
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht,
        abs_of_nonpos (show t - 1 ≤ 0 by linarith),
        min_eq_left (show -t ≤ -(t - 1) by linarith),
        max_eq_left ht,
        max_eq_left (show 2 * t - 1 ≤ 0 by linarith),
        max_eq_left (show t - 1 ≤ 0 by linarith),
        max_eq_left (show t - 2 ≤ 0 by linarith)]
    rcases le_total (t + 1) 0 with h | h
    · rw [max_eq_left h,
          min_eq_left (show (1 : ℝ) ≤ -t by linarith)]
      ring
    · rw [max_eq_right h,
          min_eq_right (show -t ≤ 1 by linarith)]
      ring
  · rw [abs_of_nonneg ht,
        max_eq_right ht,
        max_eq_right (show 0 ≤ t + 1 by linarith)]
    rcases le_total (t - 1) 0 with hu | hu
    · rw [abs_of_nonpos hu,
          max_eq_left hu,
          max_eq_left (show t - 2 ≤ 0 by linarith)]
      rcases le_total (2 * t - 1) 0 with hv | hv
      · rw [max_eq_left hv,
            min_eq_left (show t ≤ -(t - 1) by linarith),
            min_eq_right (show t ≤ 1 by linarith)]
        ring
      · rw [max_eq_right hv,
            min_eq_right (show -(t - 1) ≤ t by linarith),
            min_eq_right (show -(t - 1) ≤ 1 by linarith)]
        ring
    · rw [abs_of_nonneg hu,
          max_eq_right hu,
          max_eq_right (show 0 ≤ 2 * t - 1 by linarith),
          min_eq_right (show t - 1 ≤ t by linarith)]
      rcases le_total (t - 2) 0 with hv | hv
      · rw [max_eq_left hv,
            min_eq_right (show t - 1 ≤ 1 by linarith)]
        ring
      · rw [max_eq_right hv,
            min_eq_left (show (1 : ℝ) ≤ t - 1 by linarith)]
        ring

theorem plane_hinges (p q : ℝ) :
  2 * (p+2*(|p|-|q|)-3*max 0 (2*(|p|-|q|)-|p|)) =
   2*p + 4*|p| + 8*|q| - 3*|p+2*q| - 3*|p-2*q| := by
  rcases le_total 0 (2 * (|p| - |q|) - |p|) with h | h
  · rw [max_eq_right h]
    have hq₁ := le_abs_self q
    have hq₂ := neg_le_abs q
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp] at h ⊢
      rw [abs_of_nonneg (show 0 ≤ p + 2 * q by linarith),
          abs_of_nonneg (show 0 ≤ p - 2 * q by linarith)]
      ring
    · rw [abs_of_nonpos hp] at h ⊢
      rw [abs_of_nonpos (show p + 2 * q ≤ 0 by linarith),
          abs_of_nonpos (show p - 2 * q ≤ 0 by linarith)]
      ring
  · rw [max_eq_left h]
    have hp₁ := le_abs_self p
    have hp₂ := neg_le_abs p
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq] at h ⊢
      rw [abs_of_nonneg (show 0 ≤ p + 2 * q by linarith),
          abs_of_nonpos (show p - 2 * q ≤ 0 by linarith)]
      ring
    · rw [abs_of_nonpos hq] at h ⊢
      rw [abs_of_nonpos (show p + 2 * q ≤ 0 by linarith),
          abs_of_nonneg (show 0 ≤ p - 2 * q by linarith)]
      ring

theorem ramp_hinges (t : ℝ) : ramp t = hinge t - hinge (t-1) := by
  unfold ramp hinge
  rcases le_total t 0 with ht|ht
  · rw [max_eq_left ht, max_eq_left (show t - 1 ≤ 0 by linarith)]
    norm_num
  rw [max_eq_right ht]
  rcases le_total t 1 with h|h
  · rw [min_eq_right h, max_eq_left (by linarith : t - 1 ≤ 0), sub_zero]
  · rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ t - 1)]
    ring

theorem box_ramps {l u : ℝ} (h : l ≤ u) (t : ℝ) :
    box l u t = ramp (l-t) + ramp (t-u) := by
  unfold box ramp
  rcases le_total t l with ht|ht
  · rw [max_eq_left (show t-u ≤ l-t by linarith), max_eq_left (show t-u ≤ 0 by linarith)]
    norm_num
  rw [max_eq_left (show l-t ≤ 0 by linarith), ← max_assoc,
    max_eq_left (show l-t ≤ 0 by linarith)]
  norm_num

theorem cap_ramps (t : ℝ) : cap t = ramp (-t) + ramp t := by
  unfold cap ramp
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h, max_eq_left (by linarith : -t ≤ 0), max_eq_right h]
    norm_num
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (by linarith : 0 ≤ -t)]
    norm_num

end Plane
