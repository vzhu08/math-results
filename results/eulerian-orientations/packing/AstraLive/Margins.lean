import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real
namespace PortScale

theorem margins (X n q S F B K : ℝ) (A : ℕ)
    (hX : 512 ≤ X) (hn : X^100 ≤ n) (hq : 3 ≤ q) (hd : q+1 ≤ X)
    (hS : S ≤ X^6) (hF : F ≤ X^12) (hB : 0 ≤ B) (hB' : B ≤ X^38)
    (hK : K ≤ X) (hA : 0 < A) (ha : n ≤ q^A) :
    let δ := 1 / X^50
    let a := q - 1 / X^40
    1 < a ∧ a ≤ q ∧ 8*δ*B ≤ 1 ∧
    2*(q+1)*(F*δ+S) ≤ (q-a)*n*δ ∧
    K*B*δ + 8*δ*B*S + B*(1-a/q) + n*(q+1)/A*(q⁻¹)^A ≤
      3/X + (q+1)/A := by
  have x : 1 ≤ X := by linarith
  have x0 : 0 < X := by linarith
  have q0 : 0 < q := by linarith
  have n0 : 0 < n := (by positivity : 0 < X^100).trans_le hn
  have big (j : ℕ) (h : 1 ≤ j) : 8 ≤ X^j := by
    exact le_trans (by linarith : (8:ℝ) ≤ X) (le_self_pow₀ x (by omega))
  have d : 1/X^40 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ x)
  dsimp only
  refine ⟨by linarith, sub_le_self _ (by positivity),?_,?_,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left hB' (by positivity :
        0 ≤ 8*(1/X^50))) ?_
    calc
      _ = 8/X^12 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr (big _ (by decide))
  · have size : F*(1/X^50) ≤ X^6 := by
      refine le_trans (mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ 1/X^50)) ?_
      field_simp
      exact one_le_pow₀ x
    rw [sub_sub_cancel]
    calc
      _ ≤ 2*(q+1)*(X^6+X^6) :=
        mul_le_mul_of_nonneg_left (add_le_add size hS) (by positivity)
      _ ≤ 2*X*(X^6+X^6) := by gcongr
      _ = 4*X^7 := by ring
      _ ≤ X^3*X^7 := by gcongr; linarith [big 3 (by decide)]
      _ = 1/X^40 * X^100 * (1/X^50) := by field_simp
      _ ≤ _ := by gcongr
  · have first : K*B*(1/X^50) ≤ 1/X := by
      calc
        _ ≤ X*X^38*(1/X^50) := by gcongr
        _ = 1/X^11 := by field_simp
        _ ≤ _ := by gcongr; exact le_self_pow₀ x (by decide)
    have second : 8*(1/X^50)*B*S ≤ 1/X := by
      calc
        _ ≤ 8*(1/X^50)*B*X^6 := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ 8*(1/X^50)*X^38*X^6 := by gcongr
        _ = 8/X^6 := by field_simp
        _ ≤ _ := by field_simp; exact big _ (by decide)
    have third : B*(1-(q-1/X^40)/q) ≤ 1/X := by
      have eq : 1-(q-1/X^40)/q = 1/X^40/q := by field_simp; ring
      rw [eq]
      calc
        _ ≤ X^38*(1/X^40/1) := by gcongr; linarith
        _ = 1/X^2 := by field_simp
        _ ≤ _ := by gcongr; exact le_self_pow₀ x (by decide)
    have last : n*(q+1)/A*(q⁻¹)^A ≤ (q+1)/A := by
      rw [inv_pow]
      field_simp
      exact ha
    rw [show (3:ℝ)/X = 1/X+1/X+1/X by ring]
    exact add_le_add (add_le_add (add_le_add first second) third) last

theorem tail (X n s : ℝ) (K : ℕ) (hX : 512 ≤ X) (hs : exp s ≤ n)
    (hK : n*X ≤ (2:ℝ)^K) :
    exp (s-2/X) ≤ exp s - exp (2*s) / (2:ℝ)^K := by
  have hXp : 0 < X := by linarith
  have hpow : (0 : ℝ) < 2^K := by positivity
  have hr : exp s / (2:ℝ)^K ≤ 1 / X := by
    rw [div_le_div_iff₀ hpow hXp, one_mul]
    exact (mul_le_mul_of_nonneg_right hs hXp.le).trans hK
  have hsmall : 2 / X ≤ 1 := by
    apply (div_le_iff₀ hXp).2
    linarith
  have hnonneg : 0 ≤ 1 - 1 / X := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hXp).2
    linarith
  have he : 1 / exp (2 / X) ≤ 1 - 1 / X := by
    apply (div_le_iff₀ (Real.exp_pos (2 / X))).2
    calc
      (1 : ℝ) ≤ 1 + (1 / X) * (1 - 2 / X) :=
        le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hsmall))
      _ = (1 - 1 / X) * (2 / X + 1) := by ring
      _ ≤ (1 - 1 / X) * exp (2 / X) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hnonneg
  rw [Real.exp_sub, two_mul s, Real.exp_add]
  calc
    exp s / exp (2 / X) = exp s * (1 / exp (2 / X)) := by ring
    _ ≤ exp s * (1 - exp s / (2:ℝ)^K) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos s).le
      linarith only [he, hr]
    _ = exp s - exp s * exp s / (2:ℝ)^K := by ring


theorem abundant (X n q S x : ℝ) (hX : 512 ≤ X) (hn : 1 ≤ n)
    (hn' : n ≤ 2*X^100) (hq : 3 ≤ q) (hd : q+1 ≤ X)
    (hS : X^6 ≤ S) (hx : x ≤ log X) :
    X*log (1+n*(q+1)) + log n ≤ S*log (1+exp (-x)) := by
  have x0 : 0 < X := by linarith
  have x1 : 1 ≤ X := by linarith
  have n0 : 0 < n := by linarith
  have q0 : 0 < q := by linarith
  have loglow : 1/(2*X) ≤ log (1+exp (-x)) := by
    have h₁ : 1/X ≤ exp (-x) := by
      rw [one_div,exp_neg]
      exact (inv_le_inv₀ x0 (exp_pos _)).mpr ((exp_le_exp.mpr hx).trans (exp_log x0).le)
    have h₂ := log_le_sub_one_of_pos (by positivity : 0 < (1+1/X)⁻¹)
    rw [log_inv] at h₂
    refine le_trans ?_ (log_le_log (by positivity) (add_le_add le_rfl h₁))
    have h₃ : 1/(2*X) ≤ 1-(1+1/X)⁻¹ := by
      field_simp
      nlinarith
    linarith
  have cost : log (1+n*(q+1)) ≤ 103*X := by
    calc
      _ ≤ log (3*X^101) := by
        apply log_le_log (by positivity)
        calc
          _ ≤ 1+(2*X^100)*X := by gcongr
          _ ≤ _ := by linarith [one_le_pow₀ x1 (n := 101),show X^100 * X = X^101 by ring]
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity),log_pow]
        norm_num
        linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),log_le_sub_one_of_pos x0]
  have small : log n ≤ 103*X :=
    (log_le_log n0 (by nlinarith)).trans cost
  calc
    _ ≤ X*(103*X)+103*X := add_le_add (mul_le_mul_of_nonneg_left cost x0.le) small
    _ ≤ 206*X^2 := by nlinarith
    _ ≤ X^3/2*X^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith [le_self_pow₀ x1 (show (3:ℕ) ≠ 0 by decide)]
    _ = X^6 * (1/(2*X)) := by field_simp
    _ ≤ _ := mul_le_mul hS loglow (by positivity) ((by positivity : 0 ≤ X^6).trans hS)

end PortScale
