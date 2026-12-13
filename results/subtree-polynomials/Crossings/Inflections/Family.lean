module

public import Crossings.Inflections.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Differentiation and uniform sign samples for the subdivided-star family. -/

noncomputable section

namespace NodeReliability

private theorem oneSub_hasDerivAt (p : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
  convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p) using 1 <;> first | rfl | norm_num

private theorem oneSubPow_hasDerivAt (n : ℕ) (p : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x)^n) (-(n : ℝ) * (1 - p)^(n - 1)) p := by
  convert (oneSub_hasDerivAt p).pow n using 1
  ring

private def operatingSlope (m : ℕ) (p : ℝ) : ℝ :=
  2 - 4 * (1-p) + 3 * (1-p)^2 - ((m : ℝ) + 1) * (1-p)^m -
    (m : ℝ) * ((m : ℝ) + 2) * (1-p)^(m+1) +
    ((m : ℝ) + 1) * ((m : ℝ) + 3) * (1-p)^(m+2)

private theorem deriv_curve (m : ℕ) : deriv (curve m) = operatingSlope m := by
  funext p
  have hp := oneSubPow_hasDerivAt
  refine HasDerivAt.deriv ?_
  convert ((((((hasDerivAt_const p (1 : ℝ)).sub
    ((oneSub_hasDerivAt p).const_mul 2)).add ((hp 2 p).const_mul 2)).sub
    (hp 3 p)).add (hp (m+1) p)).add ((hp (m+2) p).const_mul (m : ℝ))).sub
    ((hp (m+3) p).const_mul ((m : ℝ) + 1)) using 1
  · rfl
  · norm_num [operatingSlope, Nat.cast_add, Nat.add_sub_cancel]
    ring

/-- The second derivative in the operating probability variable. -/
theorem curvature (m : ℕ) (hm : 1 ≤ m) (p : ℝ) :
    deriv (deriv (curve m)) p = D m (1-p) := by
  rw [deriv_curve]
  have hp := oneSubPow_hasDerivAt
  refine HasDerivAt.deriv ?_
  convert (((((hasDerivAt_const p (2 : ℝ)).sub
    ((oneSub_hasDerivAt p).const_mul 4)).add ((hp 2 p).const_mul 3)).sub
    ((hp m p).const_mul ((m : ℝ) + 1))).sub
    ((hp (m+1) p).const_mul ((m : ℝ) * ((m : ℝ) + 2)))).add
    ((hp (m+2) p).const_mul (((m : ℝ) + 1) * ((m : ℝ) + 3))) using 1
  · rfl
  · have h₀ : (1-p)^m = (1-p)^(m-1) * (1-p) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have h₁ : (1-p)^(m+1) = (1-p)^(m-1) * (1-p)^2 := by
      rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
    norm_num [D, Nat.cast_add, Nat.add_sub_cancel]
    rw [h₀, h₁]
    ring

/-- Curvature is negative at zero operating probability. -/
theorem at_one_neg (m : ℕ) : D m 1 < 0 := by
  have hx : 0 ≤ (m : ℝ) := by positivity
  rw [show D m 1 = -2 * ((m : ℝ) + 2)^2 by simp [D]; ring]
  have hpos : 0 < ((m : ℝ) + 2)^2 := by positivity
  linarith

private theorem moving_sample_pos (m : ℕ) (hm : 30 ≤ m) :
    0 < D m (1 - 3 / ((m : ℝ) + 3)) := by
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  let q : ℝ := (m : ℝ) / ((m : ℝ) + 3)
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqlt : q < 1 := by
    dsimp [q]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hexp : Real.exp 3 < 27 := by
    calc
      Real.exp 3 = Real.exp 1 ^ 3 := by
        simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 3
      _ < (3 : ℝ)^3 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_nonneg 1) (by decide)
      _ = 27 := by norm_num
  have hbase : (1 : ℝ) + 3 / (m : ℝ) ≤ Real.exp (3 / (m : ℝ)) := by
    simpa only [add_comm] using (Real.add_one_lt_exp (show 3 / (m : ℝ) ≠ 0 by positivity)).le
  have hlimit : ((1 : ℝ) + 3 / (m : ℝ))^m < 27 := by
    calc
      _ ≤ Real.exp (3 / (m : ℝ))^m := pow_le_pow_left₀ (by positivity) hbase m
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ < _ := hexp
  have hqinv : 1 / ((1 : ℝ) + 3 / (m : ℝ)) = q := by
    dsimp [q]
    field_simp
  have hqpow : (1 : ℝ) / 27 < q^(m - 1) := by
    calc
      _ < 1 / ((1 : ℝ) + 3 / (m : ℝ))^m :=
        one_div_lt_one_div_of_lt (by positivity) hlimit
      _ = q^m := by rw [← one_div_pow, hqinv]
      _ = q^(m - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      _ ≤ q^(m - 1) := mul_le_of_le_one_right (by positivity) hqlt.le
  have hqeq : 1 - 3 / ((m : ℝ) + 3) = q := by dsimp [q]; field_simp; ring
  have hbracket : (m : ℝ) + (m : ℝ) * ((m : ℝ) + 2) * q -
      ((m : ℝ) + 2) * ((m : ℝ) + 3) * q^2 = m := by
    dsimp [q]
    field_simp
    ring
  rw [hqeq, D, hbracket]
  have hterm := mul_lt_mul_of_pos_left hqpow (show 0 < ((m : ℝ) + 1) * (m : ℝ) by positivity)
  have hcoeff : 930 ≤ ((m : ℝ) + 1) * (m : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (show 0 ≤ (m : ℝ) + 31 by positivity)]
  nlinarith only [hqlt, hterm, hcoeff]

private def upperTerm (m : ℕ) : ℝ :=
  (21 / 100) * (m : ℝ)^2 * ((m : ℝ) + 1) * (7 / 10)^(m - 1)

private theorem upperTerm_lt (m : ℕ) (hm : 30 ≤ m) : upperTerm m < 19 / 100 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [upperTerm]
  | succ m hm ih =>
    have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
    have hcoeff : (7 / 10) * ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ (m : ℝ)^2 := by
      nlinarith [sq_nonneg ((m : ℝ) - 30)]
    refine lt_of_le_of_lt ?_ ih
    have hpow : (m + 1) - 1 = (m - 1) + 1 := by omega
    simp only [upperTerm, hpow, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = (7 / 10 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) *
          (21 / 100 * ((m : ℝ) + 1) * (7 / 10)^(m - 1)) := by ring
      _ ≤ (m : ℝ)^2 * (21 / 100 * ((m : ℝ) + 1) * (7 / 10)^(m - 1)) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by ring

private theorem at_seven_tenths_neg (m : ℕ) (hm : 30 ≤ m) : D m (7/10) < 0 := by
  have hx : 0 ≤ (m : ℝ) := by positivity
  have hbracket : (m : ℝ) + (m : ℝ) * ((m : ℝ) + 2) * (7/10) -
      ((m : ℝ) + 2) * ((m : ℝ) + 3) * (7/10)^2 < (21 / 100) * (m : ℝ)^2 := by
    linarith
  have hterm := mul_lt_mul_of_pos_left hbracket
    (show 0 < ((m : ℝ) + 1) * (7/10)^(m-1) by positivity)
  have hb := upperTerm_lt m hm
  unfold upperTerm at hb
  unfold D
  nlinarith only [hterm, hb]

private theorem at_two_thirds_pos (m : ℕ) (hm : 30 ≤ m) : 0 < D m (2/3) := by
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hbracket : 0 < (m : ℝ) + (m : ℝ) * ((m : ℝ) + 2) * (2/3) -
      ((m : ℝ) + 2) * ((m : ℝ) + 3) * (2/3)^2 := by
    nlinarith [sq_nonneg ((m : ℝ) - 30)]
  unfold D
  rw [show (4 : ℝ) - 6 * (2/3) = 0 by norm_num, zero_add]
  exact mul_pos (by positivity) hbracket

/-- Four alternating samples, listed in increasing order of operating probability. -/
theorem familySigns (m : ℕ) (hm : 30 ≤ m) :
    D m 1 < 0 ∧ 0 < D m (1 - 3 / ((m : ℝ) + 3)) ∧
      D m (7/10) < 0 ∧ 0 < D m (2/3) :=
  ⟨at_one_neg m, moving_sample_pos m hm, at_seven_tenths_neg m hm, at_two_thirds_pos m hm⟩

end NodeReliability
