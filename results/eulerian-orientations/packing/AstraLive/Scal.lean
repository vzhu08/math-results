import AstraLive.Rot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

theorem tangent (u x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    exp (-x*u) ≤ cosh u - x * sinh u := by
  have h (t : ℝ) : (t - (-x*u) + 1) * exp (-x*u) ≤ exp t := by
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t - (-x*u)))
      (Real.exp_pos (-x*u)).le
    rw [← Real.exp_add, sub_add_cancel] at ht
    exact ht
  have hp := mul_le_mul_of_nonneg_left (h u) (sub_nonneg.mpr hx')
  have hm := mul_le_mul_of_nonneg_left (h (-u)) (sub_nonneg.mpr hx)
  calc
    exp (-x*u) =
        ((1 - x) * ((u - (-x*u) + 1) * exp (-x*u)) +
         (x - (-1)) * ((-u - (-x*u) + 1) * exp (-x*u))) / 2 := by ring
    _ ≤ ((1 - x) * exp u + (x - (-1)) * exp (-u)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hp hm) zero_le_two
    _ = cosh u - x * sinh u := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring

theorem product_bound (hr : 2 ≤ r) (w j A a ρ : ℝ)
    (hj : 0 ≤ j) (hw : 0 < w) (hw' : w < 1) :
    let u := j*A/r
    let b := sinh u
    let c := cosh u
    let v := c-2*b*w+a*w^2
    let g := (a*c-b^2)/v
    c ≤ a → a*c-b^2 = exp ρ → 0 < v → 0 < g →
    g^r * site (dual (r := r) j) (fun _ => weight w) ≤ exp (r*ρ + j*(1+A^2)/2) := by
  intro u b c v g ha hd hv hg
  let s := 1+w^2
  let x := 2*w/s
  have hs : 0 < s := by unfold s; positivity
  have hx : 0 ≤ x := div_nonneg (by positivity) hs.le
  have hx' : x ≤ 1 := (div_le_iff₀ hs).mpr (by unfold s; nlinarith [sq_nonneg (1-w)])
  have e : x*s = 2*w := div_mul_cancel₀ _ hs.ne'
  have hv' : s*exp (-x*u) ≤ v := by
    apply (mul_le_mul_of_nonneg_left (tangent u x (by linarith) hx') hs.le).trans
    change s * (c-x*b) ≤ c-2*b*w+a*w^2
    rw [mul_sub,← mul_assoc s x b,mul_comm s x,e]
    unfold s
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg w)]
  have h : g*s ≤ exp (ρ+x*u) := by
    change (a*c-b^2)/v*s ≤ _
    rw [hd,div_mul_eq_mul_div,div_le_iff₀ hv]
    apply le_trans _ (mul_le_mul_of_nonneg_left hv' (exp_pos _).le)
    rw [← mul_assoc,mul_right_comm,← exp_add,show ρ+x*u+-x*u = ρ by ring]
  have eh : (g*s)^r ≤ exp (r*ρ+j*A*x) := by
    apply le_trans (pow_le_pow_left₀ (mul_pos hg hs).le h r)
    rw [← exp_nat_mul]
    apply le_of_eq
    congr 1
    have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    unfold u
    field_simp
  have eq : site (dual (r := r) j) (fun _ => weight w) =
      s^r * (1+j*(1-x^2)/2) := by
    rw [dual_site hr]
    change (1^2+w^2)^(r-2)*((1^2+w^2)^2+j/2*(1^2-w^2)^2) = _
    rw [one_pow,show s^r = s^(r-2)*s^2 by rw [← pow_add,Nat.sub_add_cancel hr]]
    unfold x
    field_simp
    unfold s
    ring
  rw [eq,← mul_assoc,← mul_pow]
  have he : 1+j*(1-x^2)/2 ≤ exp (j*(1-x^2)/2) := by
    rw [add_comm]; apply add_one_le_exp
  apply le_trans (mul_le_mul eh he (by nlinarith [mul_nonneg hj (show 0 ≤ 1-x^2 by nlinarith)])
    (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  nlinarith only [mul_nonneg hj (sq_nonneg (A-x))]

end PortField
end
