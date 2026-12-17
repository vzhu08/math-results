import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real
namespace PortScale

set_option maxRecDepth 4096

theorem rates (X Y n R r : ℝ) (hx : 512 ≤ X) (hy : 1 ≤ Y)
    (hn : X^100 ≤ n) (hy' : Y^10 ≤ X^8) (hc : X^80 ≤ 2*Y^100)
    (hr : 0 ≤ r) (hr' : r ≤ X) (hR : 0 < R) (hR' : R ≤ X^64) :
    let u := R*(1+1/X^10)/n
    let v := R*(1+1/Y^10)/X^80
    0 < v ∧ R ≤ 2*Y^80 ∧ n*u ≤ X^80*v*(1-r*v/2) := by
  have xp : 0 < X := by linarith
  have x : 1 ≤ X := by linarith
  have yp : 0 < Y := by linarith
  have np : 0 < n := (by positivity : 0 < X^100).trans_le hn
  intro u v
  refine ⟨by unfold v; positivity,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ hR.le (by positivity) (by decide : 5 ≠ 0)).mp
    calc
      _ ≤ (X^64)^5 := by gcongr
      _ = (X^80)^4 := by rw [← pow_mul,← pow_mul]
      _ ≤ (2*Y^100)^4 := by gcongr
      _ ≤ (2*Y^80)^5 := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
        norm_num
        gcongr; norm_num
  · have y : 1+1/Y^10 ≤ 2 := by
      linarith [(div_le_one (by positivity : 0 < Y^10)).mpr (one_le_pow₀ hy)]
    have vm : v ≤ 2 / X^16 := by
      unfold v
      calc
        _ ≤ X^64 * 2 / X^80 := by gcongr
        _ = _ := by field_simp
    have vp : 0 < v := by unfold v; positivity
    have cost : (1+1/Y^10)*(r*v/2) ≤ 2/X^15 := by
      calc
        _ ≤ 2*(X*(2/X^16)/2) := mul_le_mul y
          (div_le_div_of_nonneg_right (mul_le_mul hr' vm vp.le xp.le) (by norm_num))
          (by positivity) (by norm_num)
        _ = _ := by field_simp
    have pow : 2/X^15 ≤ 1/X^10 := by
      field_simp
      linarith [le_self_pow₀ x (by decide : 5 ≠ 0)]
    have gain : 2*(1/X^10) ≤ 1/Y^10 := by
      calc
        _ ≤ 1/X^8 := by
          field_simp
          linarith [le_self_pow₀ x (by decide : 2 ≠ 0)]
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) hy'
    rw [show n*u = R*(1+1/X^10) by unfold u; field_simp,
        show X^80*v = R*(1+1/Y^10) by unfold v; field_simp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [cost,pow,gain]) hR.le

theorem surviving (X n F K J : ℝ) (hx : 512 ≤ X) (hn : X^100 ≤ n)
    (hf : F ≤ X^12) (hk : K ≤ X) (hj : X^7 ≤ J) :
    exp (-2/X) ≤ 1 - 2*(X^80*F/n) - K*exp (-((1/X)^2*J/4)) := by
  have x : 1 ≤ X := by linarith
  have xp : 0 < X := by linarith
  have np : 0 < n := (by positivity : 0 < X^100).trans_le hn
  have h₁ : 2*(X^80*F/n) ≤ 1/(2*X) := by
    calc
      _ ≤ 2*(X^80*X^12/n) := by gcongr
      _ ≤ 2*(X^80*X^12/X^100) := by gcongr
      _ ≤ _ := by
        field_simp
        linarith [le_self_pow₀ x (by decide : 7 ≠ 0)]
  have h₂ : K * exp (-((1/X)^2*J/4)) ≤ 1/(2*X) := by
    have h : X^5/4 ≤ exp ((1/X)^2*J/4) := by
      calc
        _ = (1/X)^2*X^7/4 := by field_simp
        _ ≤ (1/X)^2*J/4 := by gcongr
        _ ≤ _ := by linarith [add_one_le_exp ((1/X)^2*J/4)]
    rw [exp_neg]
    calc
      _ ≤ X * (X^5/4)⁻¹ := by
        apply mul_le_mul hk ((inv_le_inv₀ (exp_pos _) (by positivity)).mpr h)
          (by positivity) xp.le
      _ ≤ _ := by
        field_simp
        linarith [le_self_pow₀ x (by decide : 3 ≠ 0)]
  rw [neg_div,exp_neg]
  have bound : (exp (2/X))⁻¹ ≤ 1-1/X := by
    refine ((inv_le_inv₀ (exp_pos _) (by positivity : 0 < 2/X+1)).mpr
      (add_one_le_exp _)).trans ?_
    field_simp
    nlinarith
  linarith only [bound,h₁,h₂,show 1/X=1/(2*X)+1/(2*X) by ring]

theorem rounding (X D : ℝ) (hx : 512 ≤ X) (hd : X^2 ≤ D) :
    let T := ⌊(1-2/X)*D/2⌋₊
    (1-3/X)*D ≤ 2*(T:ℝ) ∧ 2*(T:ℝ) ≤ (1-2/X)*D ∧
      log D - 6/X ≤ log (2*(T:ℝ)) := by
  intro T
  have hx0 : 0 < X := by linarith only [hx]
  have hd0 : 0 < D := lt_of_lt_of_le (pow_pos hx0 2) hd
  have hx2 : 2 ≤ X := by linarith only [hx]
  have h2 : 2 / X ≤ 1 := by
    rw [div_le_iff₀ hx0, one_mul]
    exact hx2
  have harg : 0 ≤ (1 - 2 / X) * D / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr h2) hd0.le) (by positivity)
  have hfloor : (T : ℝ) ≤ (1 - 2 / X) * D / 2 :=
    Nat.floor_le harg
  have hfloor' : (1 - 2 / X) * D / 2 < (T : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hDX : 2 ≤ D / X := by
    rw [le_div_iff₀ hx0]
    calc
      2 * X ≤ X * X := mul_le_mul_of_nonneg_right hx2 hx0.le
      _ = X ^ 2 := (pow_two X).symm
      _ ≤ D := hd
  have hlo : (1 - 3 / X) * D ≤ 2 * (T : ℝ) := by
    have heq : (1 - 3 / X) * D = (1 - 2 / X) * D - D / X := by
      ring
    rw [heq]
    linarith only [hfloor', hDX]
  have hhi : 2 * (T : ℝ) ≤ (1 - 2 / X) * D := by
    linarith only [hfloor]
  refine ⟨hlo, hhi, ?_⟩
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 3 / X := by
    have h3 : 3 / X ≤ (1 : ℝ) / 2 := by
      rw [div_le_iff₀ hx0]
      linarith only [hx]
    linarith only [h3]
  have hy : 0 < 1 - 3 / X := by
    linarith only [hhalf]
  have hinv : (1 - 3 / X)⁻¹ ≤ 1 + 6 / X := by
    rw [← one_div, div_le_iff₀ hy]
    calc
      (1 : ℝ) = (1 - 3 / X) + (6 / X) * (1 / 2) := by ring
      _ ≤ (1 - 3 / X) + (6 / X) * (1 - 3 / X) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hhalf (by positivity))
      _ = (1 + 6 / X) * (1 - 3 / X) := by ring
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at hlog
  calc
    log D - 6 / X ≤ log ((1 - 3 / X) * D) := by
      rw [Real.log_mul hy.ne' hd0.ne']
      linarith only [hlog, hinv]
    _ ≤ log (2 * (T : ℝ)) := Real.log_le_log (mul_pos hy hd0) hlo


end PortScale
