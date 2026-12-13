module

public import Crossings.Inflections.Inflections
public import Crossings.Inflections.Family
public import Crossings.Inflections.Small

@[expose] public section

/-! Exact inflection counts for the closed form, for every positive m. -/

noncomputable section
namespace NodeReliability

theorem curve_three (m : ℕ) (hm : 30 ≤ m) : ExactlyThree (curve m) := by
  have hm' : 30 ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨s₀, s₁, s₂, s₃⟩ := familySigns m hm
  apply three_of_signs (g := fun p => D m (1-p))
    (a := 3/((m:ℝ)+3)) (b := 3/10) (c := 1/3)
    (funext (curvature m (by omega))) ((D_cont m).comp (continuous_const.sub continuous_id))
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · norm_num
  · norm_num
  · simpa using s₀
  · exact s₁
  · rwa [show (1:ℝ)-3/10 = 7/10 by norm_num]
  · rwa [show (1:ℝ)-1/3 = 2/3 by norm_num]
  · intro x y z w _ hxy hyz hzw hw ex ey ez ew
    exact no_four (by omega : 3 ≤ m) (by linarith) (by linarith) (by linarith)
      (by linarith) ew ez ey ex

theorem curve_one (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 29) : ∃! t, Inflection (curve m) t := by
  apply one_of_signs (g := fun p => D m (1-p)) (funext (curvature m hm))
    ((D_cont m).comp (continuous_const.sub continuous_id))
  · simpa using at_one_neg m
  · norm_num [D]
    positivity
  · intro x y _ hxy hy ex ey
    exact small_no_pair hm hu (by linarith) (by linarith) ey ex

end NodeReliability
