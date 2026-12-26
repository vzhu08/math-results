import AstraLive.StrangStages
import AstraLive.StrangEntropy

/-! Exact integration of the tangent by its endpoint values. -/
noncomputable section
namespace StrangDG

-- For z varying from a to b, interpolate the multiplier from p to q.
-- Its affine expression in z is p - a*d + d*z.
private def primitive (a b p q z : ℝ) :=
  let d := (q-p)/(b-a)
  ((p - a*d) * (z * Real.log z) + (d/2) * (z^2 * (Real.log z + 1/2))) / (b-a)

private def contribution (a b p q : ℝ) :=
  primitive a b p q b - primitive a b p q a

private theorem primitive_deriv {f g : ℝ → ℝ} (hf : Line f) (hg : Line g)
    (hs : f 1 - f 0 ≠ 0) (x : ℝ) (hp : f x ≠ 0) :
    HasDerivAt (fun y => primitive (f 0) (f 1) (g 0) (g 1) (f y))
      ((1 + Real.log (f x)) * g x) x := by
  let d := (g 1 - g 0)/(f 1-f 0)
  have df : HasDerivAt f (f 1 - f 0) x := by
    exact (show HasDerivAt (fun y => f 0 + (f 1 - f 0)*y) (f 1-f 0) x by
      simpa only [mul_one] using
        (((hasDerivAt_id' x).const_mul (f 1-f 0)).const_add (f 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hf.interp)
  have h₁ := (df.mul (df.log hp)).const_mul (g 0 - f 0*d)
  have h₂ := ((df.pow 2).mul ((df.log hp).add_const (1/2))).const_mul (d/2)
  convert (h₁.add h₂).div_const (f 1 - f 0) using 1
  · rfl
  simp only [Pi.pow_apply,d]
  field_simp
  rw [hg.interp x, hf.interp x]
  ring

private theorem cell_integral (i j) {g} (hg : Line g) :
    (∫ x in (0 : ℝ)..1, weight i j x * g x) =
      contribution (W i j 0 0) (W i j 1 0) (g 0) (g 1) := by
  have hs : W i j 1 0 - W i j 0 0 ≠ 0 := by
    cases i <;> cases j <;> norm_num [W,shape]
  have hd (x) (hx : x ∈ Set.uIcc (0 : ℝ) 1) :=
    primitive_deriv ((start i j).1 0) hg hs x
      (posW i j x (by simpa [Set.uIcc_of_le zero_le_one] using hx)
        0 (Set.left_mem_Icc.mpr zero_le_one)).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((weight_cont i j).mul hg.continuous.continuousOn).intervalIntegrable

private theorem rate_eq {u} (h : Tensor u) :
    rate u = ∑ i : Bool, ∑ j : Bool,
      contribution (W i j 0 0) (W i j 1 0) (u i j 0 (1/2)) (u i j 1 (1/2)) :=
  Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => cell_integral i j ((h i j).1 (1/2))

theorem rate_cont {U} (hu : Family U) : ContinuousAt (fun t => rate (U t)) 0 := by
  simp only [fun t => rate_eq (hu.tensor t), Fintype.sum_bool, contribution, primitive]
  have := hu.cont
  fun_prop

private theorem logs :
    1/20000 < (1:ℝ)/8064 + (82195/508032)*Real.log (1/3) - (5/16)*Real.log (2/3)
      + (1270/3969)*Real.log (127/192) - (65/384)*Real.log (65/192) := by
  have hlo : 69 / 100 ≤ Real.log 2 := by
    have h := Real.sum_range_le_log_div (x := 1 / 3) (by norm_num) (by norm_num) 2
    rw [Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0] at h
    norm_num at h
    linarith only [h]
  have h₂ := Real.log_div (show (2:ℝ)/3 ≠ 0 by norm_num)
    (show (1:ℝ)/3 ≠ 0 by norm_num)
  have h₃ := Real.log_le_sub_one_of_pos
    (show 0 < (2:ℝ)/3 / (127/192) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h₃
  have h₄ := Real.log_le_sub_one_of_pos
    (show 0 < (65:ℝ)/192 / (1/3) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h₄
  norm_num at h₂ h₃ h₄
  linarith only [hlo,h₂,h₃,h₄]

set_option maxHeartbeats 1000000 in
theorem strict_rate (M) : 1/20000 < rate (full M 0) := by
  rw [rate_eq ((full_family M).tensor 0)]
  simp only [Fintype.sum_bool, midpoint, direction, response_zero]
  norm_num [W, shape, contribution, primitive]
  linarith only [logs]

end StrangDG
