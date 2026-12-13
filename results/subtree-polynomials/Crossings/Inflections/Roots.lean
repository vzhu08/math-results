module

public import Crossings.Inflections.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! A calculus alternative to Descartes' rule. The second derivative of the
curvature, in the failure variable, changes sign at most once on (0,∞). -/

noncomputable section
namespace NodeReliability

open Set

/-- First derivative of D in q. -/
def slope (m : ℕ) (q : ℝ) : ℝ :=
  -6 + ((m:ℝ)+1)*q^(m-2)*
    (((m:ℝ)-1)*m + (m:ℝ)^2*((m:ℝ)+2)*q -
      ((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3)*q^2)

/-- The quadratic factor of the second derivative of D. -/
def bend (m : ℕ) (q : ℝ) : ℝ :=
  ((m:ℝ)-2)*((m:ℝ)-1) + ((m:ℝ)-1)*m*((m:ℝ)+2)*q -
    ((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3)*q^2

def accel (m : ℕ) (q : ℝ) : ℝ :=
  ((m:ℝ)+1)*m*q^(m-3)*bend m q

theorem D_cont (m : ℕ) : Continuous (D m) := by unfold D; fun_prop

theorem slope_cont (m : ℕ) : Continuous (slope m) := by unfold slope; fun_prop

theorem hasSlope {m : ℕ} (hm : 3 ≤ m) (q : ℝ) :
    HasDerivAt (D m) (slope m q) q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold D slope
  have h := hasDerivAt_id' q
  have g := (hasDerivAt_const q (3+(n:ℝ)) |>.add
    (h.const_mul ((3+(n:ℝ))*(3+n+2)))).sub
      ((h.pow 2).const_mul ((3+(n:ℝ)+2)*(3+n+3)))
  push_cast
  convert ((hasDerivAt_const q (4:ℝ)).sub (h.const_mul 6)).add
    (((h.pow (3+n-1)).const_mul (3+(n:ℝ)+1)).mul g) using 1
  rw [show 3+n-1 = n+1+1 by omega, show 3+n-2 = n+1 by omega]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ, pow_zero]
  ring

theorem hasAccel {m : ℕ} (hm : 3 ≤ m) (q : ℝ) :
    HasDerivAt (slope m) (accel m q) q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold slope accel bend
  have h := hasDerivAt_id' q
  have g := (hasDerivAt_const q ((3+(n:ℝ)-1)*(3+n:ℝ)) |>.add
    (h.const_mul ((3+(n:ℝ))^2*(3+n+2)))).sub
      ((h.pow 2).const_mul ((3+(n:ℝ)+1)*(3+n+2)*(3+n+3)))
  push_cast
  convert (hasDerivAt_const q (-6:ℝ)).add
    (((h.pow (3+n-2)).const_mul (3+(n:ℝ)+1)).mul g) using 1
  rw [show 3+n-2 = n+1 by omega, show 3+n-3 = n by omega]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ, pow_zero]
  ring

/-- If the quadratic is nonpositive, it stays strictly negative to the right. -/
theorem bend_right {m : ℕ} (hm : 3 ≤ m) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : bend m x ≤ 0) : bend m y < 0 := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have a : 0 < (m:ℝ)-2 := by linarith
  have b : 0 < (m:ℝ)-1 := by linarith
  have hy := hx.trans hxy
  have h1 : 0 < (y-x)*(((m:ℝ)-2)*((m:ℝ)-1) +
      ((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3)*x*y) := by
    have : 0 < y-x := by linarith
    positivity
  apply neg_of_mul_neg_right _ hx.le
  unfold bend at *
  linarith only [h1, mul_nonpos_of_nonpos_of_nonneg h hy.le]

theorem accel_right {m : ℕ} (hm : 3 ≤ m) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : accel m x ≤ 0) : accel m y < 0 := by
  have hmp : 0 < m := by omega
  have hy := hx.trans hxy
  unfold accel at *
  have hh := nonpos_of_mul_nonpos_right h (by positivity)
  exact mul_neg_of_pos_of_neg (by positivity) (bend_right hm hx hxy hh)

theorem no_four {m : ℕ} (hm : 3 ≤ m) {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (za : D m a = 0) (zb : D m b = 0) (zc : D m c = 0) (zd : D m d = 0) : False := by
  obtain ⟨u, hu, zu⟩ := exists_hasDerivAt_eq_zero hab (D_cont m).continuousOn
    (za.trans zb.symm) (fun x _ => hasSlope hm x)
  obtain ⟨v, hv, zv⟩ := exists_hasDerivAt_eq_zero hbc (D_cont m).continuousOn
    (zb.trans zc.symm) (fun x _ => hasSlope hm x)
  obtain ⟨w, hw, zw⟩ := exists_hasDerivAt_eq_zero hcd (D_cont m).continuousOn
    (zc.trans zd.symm) (fun x _ => hasSlope hm x)
  obtain ⟨s, hs, zs⟩ := exists_hasDerivAt_eq_zero (hu.2.trans hv.1)
    (slope_cont m).continuousOn (zu.trans zv.symm) (fun x _ => hasAccel hm x)
  obtain ⟨t, ht, zt⟩ := exists_hasDerivAt_eq_zero (hv.2.trans hw.1)
    (slope_cont m).continuousOn (zv.trans zw.symm) (fun x _ => hasAccel hm x)
  exact (accel_right hm ((ha.trans hu.1).trans hs.1) (hs.2.trans ht.1) zs.le).ne zt

end NodeReliability
