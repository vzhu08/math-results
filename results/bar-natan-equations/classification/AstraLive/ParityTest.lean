import AstraLive.PlaneCore

namespace BarNatan.AnalyticPair

open Real

private lemma parity_deriv {f v : ℝ → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f (-16)) (hv : DifferentiableAt ℝ v (-16)) :
    HasDerivAt (fun y => f y * (D (v y) - D (v y - c * (16 + y))))
      (f (-16) * deriv D (v (-16)) * c) (-16) := by
  have hs := hv.hasDerivAt.sub (((hasDerivAt_id' (-16 : ℝ)).const_add 16).const_mul c)
  have ht := hf.hasDerivAt.mul
    (((derD _).comp (-16) hv.hasDerivAt).sub ((derD _).comp (-16) hs))
  convert ht using 1 <;> try rfl
  simp only [Pi.sub_apply, Function.comp_apply, add_neg_cancel, mul_zero, sub_zero, sub_self]
  ring

private lemma parity_log_bound : 2 < log (E 16) := by
  have h7 : 8 < exp 7 := by linarith [add_one_lt_exp (show (7 : ℝ) ≠ 0 by norm_num)]
  have hsq : 64 < exp 7 ^ 2 := by nlinarith
  have hx : exp 16 = exp 2 * exp 7 ^ 2 := by
    rw [sq, ← exp_add, ← exp_add]
    norm_num
  apply (lt_log_iff_exp_lt (Ep 16)).mpr
  have he := mul_lt_mul_of_pos_left hsq (exp_pos 2)
  rw [← hx] at he
  linarith [zE 16, add_one_le_exp 2]

private lemma parity_contra {F : Fn} (hf : Profile F) (a : ℝ)
    (ha : a = -log (E 16))
    (h : F (16,-16) * deriv D a = F (-16,16) * deriv D (a + 16)) : False := by
  have hF := hf.2 16 (-16)
  have hG := hf.2 (-16) 16
  rw [add_neg_cancel, E0, div_one] at hF
  rw [neg_add_cancel, E0, div_one] at hG
  have eu : exp (-a) = E 16 := by rw [ha, neg_neg, exp_log (Ep _)]
  have ew : exp (-(a + 16)) = E (-16) := by
    rw [show -(a + 16) = log (E (-16)) by rw [log_negE, ha]; ring, exp_log (Ep _)]
  have du := derD_rule a
  have dw := derD_rule (a + 16)
  have hu := D_rule a
  rw [eu] at du hu
  rw [ew] at dw
  have he : E 16 * D a + E (-16) * D (a + 16) = 2 := by
    linarith only [du, dw, h, congrArg (fun x => x * deriv D a) hF,
      congrArg (fun x => x * deriv D (a + 16)) hG]
  linarith only [he, hu, ha, parity_log_bound, Dp a, mul_pos (Ep (-16)) (Dp (a + 16))]

theorem parity_test {F U : Fn} (hf : Profile F) (hu : A U)
    (ha : U (16,-16) = -Real.log (E 16)) (c : ℝ)
    (hd : ∀ x y : ℝ, F (x,y) * (D (U (x,y)) - D (U (x,y) - c * (x+y))) =
      F (y,x) * (D (U (x,y) + (x-y)/2) - D (U (x,y) + (x-y)/2 - c * (x+y)))) :
    c = 0 := by
  by_contra hc
  have hF : DifferentiableAt ℝ (fun y : ℝ => F (16,y)) (-16) :=
    ((hf.1 (16,-16)).comp₂ analyticAt_const analyticAt_id).differentiableAt
  have hG : DifferentiableAt ℝ (fun y : ℝ => F (y,16)) (-16) :=
    ((hf.1 (-16,16)).comp₂ analyticAt_id analyticAt_const).differentiableAt
  have hU : DifferentiableAt ℝ (fun y : ℝ => U (16,y)) (-16) :=
    ((hu (16,-16)).comp₂ analyticAt_const analyticAt_id).differentiableAt
  have hV : DifferentiableAt ℝ (fun y : ℝ => U (16,y) + (16-y)/2) (-16) :=
    hU.add (((hasDerivAt_id' (-16 : ℝ)).const_sub 16).div_const 2).differentiableAt
  have hl := parity_deriv c hF hU
  rw [funext (hd 16)] at hl
  have h := mul_right_cancel₀ hc (hl.unique (parity_deriv c hG hV))
  rw [show ((16 : ℝ) - -16) / 2 = 16 by norm_num] at h
  exact parity_contra hf _ ha h

end BarNatan.AnalyticPair
