import AstraLive.PlaneCore
import AstraLive.PlaneDivision
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

lemma profile_exists : ∃ F, Profile F := by
  let g : Fn := fun p => 1 - E p.1 / E (p.1+p.2)
  have hg : A g := fun p => analyticAt_const.sub
    (((anaE p.1).comp analyticAt_fst).div
      ((anaE (p.1+p.2)).comp (f := fun p : P => p.1 + p.2) (analyticAt_fst.add analyticAt_snd)) (Ep _).ne')
  have hz (x : ℝ) : g (x,0) = 0 := by simp [g,div_self (Ep x).ne']
  obtain ⟨F,ha,hq⟩ := plane_divide g hg hz
  exact ⟨F,ha,fun x y => (hq x y).symm⟩

variable {F : Fn}

lemma Profile.diff (h : Profile F) (x y : ℝ) :
    y * (F (x,y) * E (x+y)) = E (x+y) - E x := by
  rw [← mul_assoc,h.2,sub_mul,one_mul,div_mul_cancel₀ _ (Ep _).ne']

lemma Profile.axis (h : Profile F) (x : ℝ) :
    F (x,0) * E x = deriv E x := by
  have hf : DifferentiableAt ℝ (fun y => F (x,y)) 0 :=
    ((h.1 (x,0)).comp₂ analyticAt_const analyticAt_id).differentiableAt
  have he := (derE (x+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
  have hh := (hasDerivAt_id' (0:ℝ)).mul (hf.hasDerivAt.mul he)
  change HasDerivAt (fun y => y * (F (x,y) * E (x+y))) _ _ at hh
  rw [funext (h.diff x)] at hh
  simpa only [Pi.mul_apply,Function.comp_apply,add_zero,one_mul,zero_mul,mul_one] using
    hh.unique (he.sub_const (E x))

lemma Profile.zero (h : Profile F) : F (0,0) = 1/2 := by
  simpa only [derE0,E0,mul_one] using h.axis 0

lemma Profile.pos (h : Profile F) (x y : ℝ) : 0 < F (x,y) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · apply pos_of_mul_pos_left _ (Ep (x+y)).le
    by_contra! hn
    have hn' := mul_nonneg_of_nonpos_of_nonpos hy.le hn
    rw [h.diff] at hn'
    exact (sub_neg.mpr (incE (show x+y < x by linarith))).not_ge hn'
  · apply pos_of_mul_pos_left _ (Ep x).le
    rw [h.axis]
    exact derEp x
  · apply pos_of_mul_pos_left _ (Ep (x+y)).le
    apply pos_of_mul_pos_right _ hy.le
    rw [h.diff]
    exact sub_pos.mpr (incE (by linarith))

lemma Profile.neg (h : Profile F) (x y : ℝ) : F (-x,-y) = F (y,x) := by
  refine off_point (g := fun b => F (-x,-b)) (h := fun b => F (b,x))
    (h.1.cont.comp (continuous_const.prodMk continuous_id.neg))
    (h.1.cont.comp (continuous_id.prodMk continuous_const)) 0 ?_ y
  intro b hb
  have he : E (-x) / E (-x + -b) = exp b * (E x / E (x+b)) := by
    rw [← neg_add,negE,negE,← mul_div_assoc]
    field_simp [(Ep _).ne',(exp_pos _).ne']
    rw [show exp (-x) = exp b * exp (-(x+b)) by rw [← exp_add]; congr 1; ring]
    ring
  have h₁ := h.2 (-x) (-b)
  have h₂ := weighted h b x
  rw [he] at h₁
  rw [h.2, sub_sub_cancel] at h₂
  apply mul_left_cancel₀ hb
  linarith

lemma Profile.anti (h : Profile F) (x : ℝ) : x * F (x,-x) = E x - 1 := by
  have he := h.2 x (-x)
  rw [add_neg_cancel,E0,div_one] at he
  linarith

end
end BarNatan.AnalyticPair
