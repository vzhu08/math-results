import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Metric Set
namespace PortDisk

private theorem ends (a b c x : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c < a)
    (hm : 2*b < a+c) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < (a-b*x)^2-(b-c*x)^2 := by
  have hdiff : 0 < (a-b*x) - (b-c*x) := by
    have hleft := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr h.le)
    have hright := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hx) (sub_pos.mpr hm)
    linarith only [hleft, hright]
  have hsum : 0 < (a-b*x) + (b-c*x) := by
    have hbound := mul_nonneg (add_nonneg hb hc) (sub_nonneg.mpr hx')
    linarith only [h, hbound]
  calc
    0 < ((a-b*x) - (b-c*x)) * ((a-b*x) + (b-c*x)) := mul_pos hdiff hsum
    _ = (a-b*x)^2-(b-c*x)^2 := by ring

theorem strict (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c < a)
    (hm : 2*b < a+c) (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (a:ℂ) + b*(u+v) + c*u*v ≠ 0 := by
  have hn : ‖(b:ℂ)+c*u‖ < ‖(a:ℂ)+b*u‖ := by
    have eq : ‖(a:ℂ)+b*u‖^2 - ‖(b:ℂ)+c*u‖^2 =
        ((a-b*‖u‖)^2-(b-c*‖u‖)^2) + 2*b*(a-c)*(u.re+‖u‖) := by
      have e := Complex.sq_norm u
      rw [Complex.normSq_apply] at e
      rw [Complex.sq_norm,Complex.sq_norm]
      simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      linear_combination (c^2-b^2)*e
    have hr : 0 ≤ u.re+‖u‖ := by linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← sub_pos,eq]
    have : 0 < a-c := sub_pos.mpr h
    exact add_pos_of_pos_of_nonneg (ends _ _ _ _ hb hc h hm (norm_nonneg _) hu) (by positivity)
  intro he
  have eq : (a:ℂ)+b*u = -(((b:ℂ)+c*u)*v) := by linear_combination he
  rw [eq,norm_neg,norm_mul] at hn
  exact hn.not_ge (mul_le_of_le_one_right (norm_nonneg _) hv)

private theorem inner (u : ℂ) (δ : ℝ) (hδ : 0 < δ) (hu : ‖u‖ < 1+δ) :
    ∃ x : ℂ, ‖x‖ ≤ 1 ∧ dist u x < δ := by
  by_cases h : ‖u‖ ≤ 1
  · exact ⟨u,h,by simpa⟩
  have hn : 1 < ‖u‖ := lt_of_not_ge h
  have hp : 0 < ‖u‖ := by linarith
  refine ⟨u/(‖u‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  · rw [dist_eq_norm,div_eq_mul_inv]
    have e : u - u * (‖u‖:ℂ)⁻¹ = u * (((1:ℝ)-‖u‖⁻¹:ℝ):ℂ) := by
      push_cast
      ring
    rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr
      (inv_le_one_of_one_le₀ hn.le)),mul_sub,mul_one,mul_inv_cancel₀ hp.ne']
    linarith

theorem collar (H : ℂ → ℂ → ℂ → ℂ)
    (hH : Continuous (fun p : ℂ × ℂ × ℂ => H p.1 p.2.1 p.2.2))
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → H s u v ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ z u v : ℂ, ‖(s:ℂ)-z‖ < δ →
      ‖u‖ < 1+δ → ‖v‖ < 1+δ → H z u v ≠ 0 := by
  let D := closedBall (0:ℂ) 1
  let S := Complex.ofReal '' Icc (0:ℝ) 1
  have c : IsCompact (S ×ˢ (D ×ˢ D)) :=
    (isCompact_Icc.image Complex.continuous_ofReal).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have inc : S ×ˢ (D ×ˢ D) ⊆ {p : ℂ × ℂ × ℂ | H p.1 p.2.1 p.2.2 ≠ 0} := by
    rintro ⟨z,u,v⟩ ⟨⟨s,hs,he⟩,hu,hv⟩
    change (s:ℂ) = z at he
    subst z
    exact h _ hs u v (by simpa [D,mem_closedBall] using hu) (by simpa [D,mem_closedBall] using hv)
  obtain ⟨δ,hδ,hU⟩ := c.exists_thickening_subset_open
    (isOpen_ne_fun hH (continuous_const (y:=(0:ℂ)))) inc
  refine ⟨δ,hδ,?_⟩
  intro s hs z u v hz hu hv
  obtain ⟨x,hx,hux⟩ := inner u δ hδ hu
  obtain ⟨y,hy,hvy⟩ := inner v δ hδ hv
  apply hU (a := (z,u,v))
  apply mem_thickening_iff.mpr
  refine ⟨((s:ℂ),x,y),⟨⟨s,hs,rfl⟩,?_,?_⟩,?_⟩
  · simpa [D,mem_closedBall] using hx
  · simpa [D,mem_closedBall] using hy
  · have hsz : dist z (s:ℂ) < δ := by rwa [dist_comm,dist_eq_norm]
    simpa only [Prod.dist_eq,max_lt_iff] using And.intro hsz (And.intro hux hvy)

private theorem blend (s x y : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1-s)*x+s*y := by
  rcases hs with ⟨hs,hs'⟩
  rcases hs.eq_or_lt with e | h
  · subst s; simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs') hx.le) (mul_pos h hy)

theorem segment (a b c w g : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c < a) (hm : 2*b < a+c)
    (hw : 0 ≤ w) (hw' : w < 1) (hg : 0 < g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ z u v : ℂ, ‖(s:ℂ)-z‖ < δ →
      ‖u‖ < 1+δ → ‖v‖ < 1+δ →
      (1-z)*g*(1+w*u)*(1+w*v) + z*((a:ℂ)+b*(u+v)+c*u*v) ≠ 0 := by
  refine collar (fun z u v => (1-z)*g*(1+w*u)*(1+w*v) + z*((a:ℂ)+b*(u+v)+c*u*v))
    (by fun_prop) ?_
  intro s hs u v hu hv
  have h0 := hs.1
  have h1 := sub_nonneg.mpr hs.2
  have h2 : 0 < g-g*w^2 := by nlinarith [mul_pos hg (show 0 < 1-w^2 by nlinarith)]
  have h3 : 0 < g+g*w^2-2*(g*w) := by
    rw [show g+g*w^2-2*(g*w) = g*(1-w)^2 by ring]
    exact mul_pos hg (pow_pos (by linarith) _)
  have ht := strict ((1-s)*g+s*a) ((1-s)*(g*w)+s*b) ((1-s)*(g*w^2)+s*c)
    (by positivity) (by positivity)
    (by linarith only [blend s _ _ hs h2 (sub_pos.mpr h)])
    (by linarith only [blend s _ _ hs h3 (sub_pos.mpr hm)]) u v hu hv
  intro he
  apply ht
  push_cast
  linear_combination he

end PortDisk
