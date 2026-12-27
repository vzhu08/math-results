import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OrbitWidth.indicator_loss
    (p k c : ℕ) (hp : 2 ≤ p) (hc : c ≤ k)
    (d a : ℝ) (hd : 2 ≤ d) (ha : 0 < a) (ratio : d = a * (p : ℝ)^k) :
    (c : ℝ) * a * (1 - 1 / (p : ℝ)) ≤
      (((p : ℝ) - 1) / ((p : ℝ) + 1)) * (d - 1 / d) := by
  have he (n : ℕ) : (n + 1) * p ≤ p ^ (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        _ ≤ ((n+1)*2) * p := Nat.mul_le_mul_right _ (by omega)
        _ ≤ ((n+1)*p) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  have hcp : c * p ≤ p^k := by
    cases k with
    | zero => simp [show c = 0 by omega]
    | succ n => exact (Nat.mul_le_mul_right _ hc).trans (he n)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0 : ℝ) < p := by linarith
  have hd' : 0 < d := by linarith
  have hh : (c : ℝ) * p ≤ (p:ℝ)^k := by exact_mod_cast hcp
  have hca : 0 ≤ (c:ℝ)*a := mul_nonneg (Nat.cast_nonneg _) ha.le
  have hb : (c:ℝ)*a*p ≤ d := by
    rw [ratio,mul_comm (c:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hh ha.le
  have hsq : 4*((p:ℝ)-1) ≤ p^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  have hl : (c:ℝ)*a*(1-1/(p:ℝ)) ≤ d/4 := by
    rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by rw [sub_div,div_self hp'.ne'],← mul_div_assoc]
    apply (div_le_iff₀ hp').mpr
    have h := mul_le_mul_of_nonneg_left hsq hca
    have h' := mul_le_mul_of_nonneg_right hb hp'.le
    linarith only [h,h']
  have hr : 1/3 ≤ ((p:ℝ)-1)/((p:ℝ)+1) := by
    apply (le_div_iff₀ (by linarith : 0 < (p:ℝ)+1)).mpr
    linarith
  have hz : 1/d ≤ d/4 := by
    apply (div_le_iff₀ hd').mpr
    nlinarith
  calc
    _ ≤ d/4 := hl
    _ = (1/3) * (3*d/4) := by ring
    _ ≤ _ := mul_le_mul hr (by linarith) (by linarith) (by linarith)
