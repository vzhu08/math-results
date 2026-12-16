import AstraLive.OddQuadratic

/-! The angular variables lie in the sum-zero plane. Opposite rays
are handled separately, so w in [0,1] covers half a circle. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

def ray (i : Fin 3) (w : ℝ) : ℝ :=
  if i = 0 then Real.cos (Real.pi*w)
  else if i = 1 then (-Real.cos (Real.pi*w) + Real.sqrt 3 * Real.sin (Real.pi*w))/2
  else (-Real.cos (Real.pi*w) - Real.sqrt 3 * Real.sin (Real.pi*w))/2

@[fun_prop] theorem ray_smooth (i : Fin 3) : ContDiff ℝ ∞ (ray i) := by
  unfold ray
  fin_cases i <;> simp <;> fun_prop

def bearing (ρ : ℝ) (i : Fin 3) (w : ℝ) := ρ * ray i w

theorem bearing_sum (ρ w : ℝ) : ∑ i, bearing ρ i w = 0 := by
  simp [Fin.sum_univ_three, bearing, ray]
  ring

theorem ray_square (w : ℝ) : ∑ i, (ray i w)^2 = 3/2 := by
  simp [Fin.sum_univ_three, ray]
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination (Real.sin (Real.pi*w))^2 / 2 * he +
    (3/2) * Real.sin_sq_add_cos_sq (Real.pi*w)

theorem ray_bound (i : Fin 3) (w : ℝ) : |ray i w| ≤ 2 := by
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => (ray j w)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [ray_square] at hi
  nlinarith [sq_abs (ray i w)]

theorem bearing_square (ρ w : ℝ) : ∑ i, (bearing ρ i w)^2 = ρ^2 * (3/2) := by
  simp only [bearing, mul_pow, ← Finset.mul_sum, ray_square]

def polarQH (ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ∑ i, (((bearing ρ i p.2.2)^2 : ℝ) : ℂ) * quadH (p.1,p.2.1 * bearing ρ i p.2.2)

theorem polarQH_smooth (ρ : ℝ) : ContDiff ℝ ∞ (polarQH ρ) := by
  have hq := quadH_smooth
  unfold polarQH bearing
  fun_prop

def polarCH (ρ : ℝ) := ρ^2 * (3/2) * (quadH (0,0)).re

theorem polarCH_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < polarCH ρ := by
  unfold polarCH
  have := quadH_pos
  positivity

theorem polarQH_zero (ρ w : ℝ) : polarQH ρ (0,0,w) = (polarCH ρ : ℂ) := by
  have h : ((quadH (0,0)).re : ℂ) = quadH (0,0) := by
    apply Complex.ext <;> simp [quadH_im]
  simp only [polarQH, zero_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, bearing_square,
    polarCH, Complex.ofReal_mul, h]

def angularLambdaH (ρ s r w : ℝ) :=
  1 - ∑ i, oddSymbol (((criticalH-s : ℝ) : ℂ) * phase (r * bearing ρ i w))

theorem angularLambdaH_eq (ρ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 criticalH) (r w : ℝ) :
    angularLambdaH ρ s r w = (s : ℂ) * slopeH s + ((r^2 : ℝ) : ℂ) * polarQH ρ (s,r,w) := by
  have he (i : Fin 3) : -oddSymbol (((criticalH-s : ℝ) : ℂ) * phase (r * bearing ρ i w)) =
      signedH (s,0) + ((bearing ρ i w : ℝ) : ℂ) * ((r : ℂ) * divSecond signedH (s,0)) +
        ((r^2 : ℝ) : ℂ) * ((((bearing ρ i w)^2 : ℝ) : ℂ) * quadH (s,r*bearing ρ i w)) := by
    rw [← signedH_eq hs, signedH_quad s (r*bearing ρ i w), mul_pow, Complex.ofReal_mul,
      Complex.ofReal_mul]
    ring
  unfold angularLambdaH polarQH
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
    bearing_sum, Complex.ofReal_zero, zero_mul, add_zero, ← Finset.mul_sum]
  rw [← oddConstant hs]
  push_cast
  ring

end YoungRuns
