import AstraLive.YoungRuns1a.QuadraticG
import AstraLive.YoungRuns1a.PolarChange

/-! Adapt the rays of YoungRuns.OddPolarSymbol.
Our first and second coordinates are the turns of X and Z. -/
namespace YoungRuns1a
open Set Filter
open scoped Topology ContDiff
noncomputable section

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

def polarQG (ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ∑ i, (((bearing ρ i p.2.2)^2 : ℝ) : ℂ) * quadG (p.1,p.2.1 * bearing ρ i p.2.2)

theorem polarQG_smooth (ρ : ℝ) : ContDiff ℝ ∞ (polarQG ρ) := by
  have hq := quadG_smooth
  unfold polarQG bearing
  fun_prop

def polarCG (ρ : ℝ) := ρ^2 * (3/2) * (quadG (0,0)).re

theorem polarCG_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < polarCG ρ := by
  unfold polarCG
  have := quadG_pos
  positivity

theorem polarQG_zero (ρ w : ℝ) : polarQG ρ (0,0,w) = (polarCG ρ : ℂ) := by
  have h : ((quadG (0,0)).re : ℂ) = quadG (0,0) := by
    apply Complex.ext <;> simp [quadG_im]
  simp only [polarQG, zero_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, bearing_square,
    polarCG, Complex.ofReal_mul, h]


theorem chartPoint_eq (ρ r w : ℝ) :
    chartPoint ρ r w = (r*bearing ρ 0 w,r*bearing ρ 1 w) := by
  rw [chartPoint,circlePoint,stretch_apply]
  ext <;> simp [bearing,ray] <;> ring

@[fun_prop] theorem chart_smooth (ρ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => chartPoint ρ p.1 p.2) := by
  simp only [chartPoint_eq,bearing]
  fun_prop

theorem angularLambdaG_eq (ρ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (1/2)) (r w : ℝ) :
    lambda s (chartPoint ρ r w) = (s : ℂ) * slopeG s + ((r^2 : ℝ) : ℂ) * polarQG ρ (s,r,w) := by
  have he (i : Fin 3) : signedG (s,r * bearing ρ i w) =
      signedG (s,0) + ((bearing ρ i w : ℝ) : ℂ) * ((r : ℂ) * YoungRuns.divSecond signedG (s,0)) +
        ((r^2 : ℝ) : ℂ) * ((((bearing ρ i w)^2 : ℝ) : ℂ) * quadG (s,r*bearing ρ i w)) := by
    rw [signedG_quad s (r*bearing ρ i w),mul_pow,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  have hb : -(r * bearing ρ 0 w) - r * bearing ρ 1 w = r * bearing ρ 2 w := by
    have hh := bearing_sum ρ w
    rw [Fin.sum_univ_three] at hh
    linear_combination -r * hh
  rw [chartPoint_eq,lambda_signed hs,hb,← Fin.sum_univ_three (fun i => signedG (s,r*bearing ρ i w))]
  unfold polarQG
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
    bearing_sum, Complex.ofReal_zero, zero_mul, add_zero, ← Finset.mul_sum]
  rw [← constantG hs]
  push_cast
  ring

end
end YoungRuns1a
