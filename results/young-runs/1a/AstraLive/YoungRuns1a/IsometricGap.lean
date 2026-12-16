import AstraLive.YoungRuns1a.Compression
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace YoungRuns1a
open scoped InnerProductSpace
noncomputable section

/-- Coefficient of the squared first difference for an isometry. -/
def gapConstant (t : ℝ) : ℝ := t^3 / (2 * (1-t+t^2) * (1+t+t^2))

def scalarWeight (t : ℝ) : ℝ := t^2 / (1-t+t^2)

private theorem gap_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (t : ℝ) (ht : 0 ≤ t) (hb : ‖b‖ = ‖a‖) (hc : ‖c‖ = ‖a‖)
    (hbc : ⟪b, c⟫_ℝ = ⟪a, b⟫_ℝ) :
    ‖a - t • b + t^2 • c‖^2 - (1-t+t^2) * ⟪c, a - t • b + t^2 • c⟫_ℝ =
      (t * (1+t+t^2) * ‖a-b‖^2 + (1-t-t^2) * ‖a-c‖^2) / 2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (sq_nonneg t), inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, hc,
    real_inner_comm a c, real_inner_comm b c, hbc]
  ring

private theorem gap_scalar {t a b c d e : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h : a - (1-t+t^2) * b =
      (t * (1+t+t^2) * c^2 + (1-t-t^2) * d^2) / 2)
    (he : 0 ≤ e) (hle : e ≤ (1+t+t^2) * c) :
    gapConstant t * e^2 ≤ scalarWeight t * a - t^2 * b := by
  have h₁ : 0 < 1-t+t^2 := by nlinarith [sq_nonneg t]
  have h₂ : 0 < 1+t+t^2 := by positivity
  have h₃ : 0 ≤ 1-t-t^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hle 2) (show 0 ≤ t^3 by positivity)
  have hd : 0 ≤ t^2 * (1+t+t^2) * ((1-t-t^2) * d^2) := by positivity
  unfold gapConstant scalarWeight
  field_simp
  linear_combination -2 * t^2 * (1+t+t^2) * h + hb + hd

theorem runWeight_mul_den {R : Type*} [NormedRing R] [CompleteSpace R]
    {T : R} (ht : ‖T‖ ≤ 1 / 2) : runWeight T * runDen T = T * T := by
  have hc : Commute T (runDen T) :=
    ((Commute.one_right T).sub_right (Commute.refl T)).add_right
      ((Commute.refl T).mul_right (Commute.refl T))
  rw [runWeight, mul_assoc, (hc.mul_left hc).eq, ← mul_assoc,
    Ring.inverse_mul_cancel _ (den_unit_closed ht), one_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Nontrivial V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem norm_den {T : V →L[ℂ] V} {t : ℝ} (hT : ‖T‖ ≤ t) :
    ‖runDen T‖ ≤ 1+t+t^2 := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans (by rw [norm_one]; gcongr)
  · rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hT hT (norm_nonneg _) ((norm_nonneg _).trans hT))

/-- No spectral theorem is needed for this rational symbol. Write
u = (1 - tU + t²U²)v and expand the real quadratic form in differences of v. -/
theorem isometric_gap (U : V →L[ℂ] V) (hU : ∀ v, ‖U v‖ = ‖v‖)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (u : V) :
    gapConstant t * ‖u - U u‖^2 ≤ scalarWeight t * ‖u‖^2 -
      (⟪runWeight ((t : ℂ) • U) u, u⟫_ℂ).re := by
  let T := (t : ℂ) • U
  have hT : ‖T‖ ≤ t := by
    unfold T
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht (U.opNorm_le_bound zero_le_one (by simp [hU]))
  let D := runDen T
  let v := Ring.inverse D u
  have hv : D v = u := by
    change (D * Ring.inverse D) u = u
    rw [Ring.mul_inverse_cancel _ (den_unit_closed (hT.trans ht'))]
    rfl
  have hd : D v = v - (t : ℂ) • U v + ((t^2 : ℝ) : ℂ) • U (U v) := by
    simp only [D, runDen, add_apply, sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, T, smul_apply,
      map_smul, smul_smul, Complex.ofReal_mul, sq]
  have hw : runWeight T u = ((t^2 : ℝ) : ℂ) • U (U v) := by
    rw [← hv, ← mul_apply_eq_comp, runWeight_mul_den (hT.trans ht')]
    simp only [mul_apply_eq_comp, T, smul_apply, map_smul, smul_smul,
      Complex.ofReal_mul, sq]
  have hdiff : u - U u = D (v - U v) := by
    rw [map_sub, ← hv, hd]
    simp only [D, runDen, add_apply, sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, T, smul_apply,
      map_smul, smul_smul, Complex.ofReal_mul, sq, map_add, map_sub]
  have hle : ‖u - U u‖ ≤ (1+t+t^2) * ‖v - U v‖ := by
    rw [hdiff]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_den hT) (norm_nonneg _))
  rw [hw, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  let _ := InnerProductSpace.rclikeToReal ℂ V
  have hbc : ⟪U v, U (U v)⟫_ℝ = ⟪v, U v⟫_ℝ := by
    have h := congrArg (fun w : ℝ => w^2) (hU (v - U v))
    simp only [map_sub, norm_sub_sq_real, hU] at h
    linarith
  apply gap_scalar (d := ‖v - U (U v)‖) ht ht' _ (norm_nonneg _) hle
  rw [← hv, hd, Complex.coe_smul, Complex.coe_smul]
  exact gap_identity v (U v) (U (U v)) t ht (hU _) ((hU _).trans (hU _)) hbc

end
end YoungRuns1a
