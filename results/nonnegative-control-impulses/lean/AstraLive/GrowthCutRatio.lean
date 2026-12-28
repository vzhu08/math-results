import AstraLive.GrowthPoly
import AstraLive.GrowthWeight

noncomputable section
namespace NonnegativeControl.GrowthCut
open Polynomial Set

def Far (D : ℝ) (Q : Polynomial ℂ) (x : ℝ) := ∀ u ∈ Q.roots, D ≤ |x-u.re|

lemma factor_est {x : ℝ} {z : ℂ} {d : ℝ} (hd : 0 < d) (hz : 1/d ≤ |x-z.re|) (y : ℝ) :
    ‖(y:ℂ)-z‖ ≤ Real.exp (d*|y-x|) * ‖(x:ℂ)-z‖ := by
  have hs : 1 ≤ d * ‖(x:ℂ)-z‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hz.trans (by simpa using Complex.abs_re_le_norm ((x:ℂ)-z)))
  calc
    _ ≤ |y-x| + ‖(x:ℂ)-z‖ := by
      have h := norm_add_le ((y:ℂ)-(x:ℂ)) ((x:ℂ)-z)
      rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
    _ ≤ (d*|y-x|+1) * ‖(x:ℂ)-z‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (y-x))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)

lemma poly_est (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ D : ℝ, 0 < D ∧ ∀ Q : Polynomial ℂ, Q.natDegree ≤ n → ∀ x, Far D Q x →
      ∀ y : ℝ, ‖Q.eval (y:ℂ)‖ ≤ Real.exp (d*|y-x|) * ‖Q.eval (x:ℂ)‖ := by
  induction n generalizing d with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro Q hQ x _ y
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ), eval_C, eval_C]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  | succ n ih =>
    have hd' := half_pos hd
    obtain ⟨D,hD,hprev⟩ := ih hd'
    refine ⟨max D (1/(d/2)), hD.trans_le (le_max_left _ _), ?_⟩
    intro P hP x hx y
    have far (u) (hu : u ∈ P.roots) := (le_max_left _ _).trans (hx u hu)
    by_cases hl : P.natDegree ≤ n
    · apply (hprev P hl x far y).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (half_le_self hd.le) (abs_nonneg _))
    have hp : P ≠ 0 := by rintro rfl; simp at hl
    have hdeg : P.degree ≠ 0 := by
      rw [degree_eq_natDegree hp]
      exact_mod_cast (show P.natDegree ≠ 0 by omega)
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hdeg
    have hf := factor_est hd' ((le_max_right _ _).trans (hx z ((mem_roots hp).mpr hz))) y
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr hz
    rw [natDegree_mul (X_sub_C_ne_zero z) (right_ne_zero_of_mul hp), natDegree_X_sub_C] at hP
    have hfar : Far D Q x := by
      intro u hu
      apply far
      rw [roots_mul hp]
      exact Multiset.mem_add.mpr (Or.inr hu)
    have he := hprev Q (by omega) x hfar y
    simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    refine (mul_le_mul hf he (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul, add_halves]

lemma weight_cont (P : ℂ → Polynomial ℂ) (z : ℂ) : Continuous (weightAt P z) := by
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (((P z).continuous.comp Complex.continuous_ofReal).norm)

lemma weight_nonneg (P : ℂ → Polynomial ℂ) (z : ℂ) (x : ℝ) : 0 ≤ weightAt P z x :=
  mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

lemma weight_pos {P : ℂ → Polynomial ℂ} {z : ℂ} {x D : ℝ}
    (hD : 0 < D) (hz : P z ≠ 0) (h : Far D (P z) x) : 0 < weightAt P z x := by
  apply mul_pos (Real.exp_pos _)
  apply norm_pos_iff.mpr
  intro he
  have hh := h (x:ℂ) ((mem_roots hz).mpr he)
  simp only [Complex.ofReal_re, sub_self, abs_zero] at hh
  exact hD.not_ge hh

def Controlled (P : ℂ → Polynomial ℂ) (z : ℂ) (d D : ℝ) : Prop :=
  ∀ x : ℝ, Far D (P z) x → ∀ y : ℝ,
    ‖(P z).eval (y:ℂ)‖ ≤ Real.exp (d*|y-x|) * ‖(P z).eval (x:ℂ)‖

variable {P : ℂ → Polynomial ℂ} {z w : ℂ} {x y d D : ℝ}

lemma Controlled.step (hz : Controlled P z d D) (hx : Far D (P z) x) (y : ℝ) :
    weightAt P z y ≤ Real.exp (z.re*(y-x) + d*|y-x|) * weightAt P z x := by
  apply (mul_le_mul_of_nonneg_left (hz x hx y) (Real.exp_nonneg (z.re*y))).trans_eq
  unfold weightAt
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

lemma decay (hz : Controlled P z d D) (hw : Controlled P w d D)
    (hx : Far D (P z) x) (hy : Far D (P w) y) (hc : weightAt P z x ≤ weightAt P w x)
    (hgap : 3*d*|y-x| ≤ (w.re-z.re)*(y-x)) :
    weightAt P z y ≤ Real.exp (-d*|y-x|) * weightAt P w y := by
  have h := hc.trans (hw.step hy x)
  refine (hz.step hx y).trans ((mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans ?_)
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _ _)
  rw [Real.exp_le_exp, abs_sub_comm x y]
  linarith

def Crossing (P : ℂ → Polynomial ℂ) (D : ℝ) (z w : ℂ) (x : ℝ) : Prop :=
  Far D (P z) x ∧ Far D (P w) x ∧ weightAt P z x = weightAt P w x ∧ 0 < weightAt P z x

def mark (P : ℂ → Polynomial ℂ) (D : ℝ) (z w : ℂ) : ℝ := by
  classical
  exact if h : ∃ x, Crossing P D z w x then h.choose else 0

lemma crossing_unique (hd : 0 < d) (hz : Controlled P z d D) (hw : Controlled P w d D)
    (gap : 3*d ≤ |w.re-z.re|) (hx : Crossing P D z w x) (hy : Crossing P D z w y) :
    x = y := by
  obtain ⟨hxz,hxw,hex,_⟩ := hx
  obtain ⟨hyz,hyw,hey,hpos⟩ := hy
  by_contra hne
  have hn : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have he : Real.exp (-d*|y-x|) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hn)
  have hh := mul_le_mul_of_nonneg_right gap hn.le
  rw [← abs_mul] at hh
  have contra : weightAt P z y ≤ Real.exp (-d*|y-x|) * weightAt P z y := by
    rcases le_total 0 ((w.re-z.re)*(y-x)) with h | h
    · rw [abs_of_nonneg h] at hh
      have hf := decay hz hw hxz hyw hex.le hh
      rwa [← hey] at hf
    · rw [abs_of_nonpos h, ← neg_mul, neg_sub] at hh
      have hf := decay hw hz hxw hyz hex.ge hh
      rwa [← hey] at hf
  exact (mul_lt_of_lt_one_left hpos he).not_ge contra

lemma crossing_eq_mark (hd : 0 < d) (hz : Controlled P z d D) (hw : Controlled P w d D)
    (gap : 3*d ≤ |w.re-z.re|) (hx : Crossing P D z w x) : x = mark P D z w := by
  have h : ∃ x, Crossing P D z w x := ⟨x,hx⟩
  rw [mark, dite_eq_left h]
  exact crossing_unique hd hz hw gap hx h.choose_spec

lemma propagate {a b : ℝ} (hab : a ≤ b) (hd : 0 < d) (hD : 0 < D)
    (hz : Controlled P z d D) (hw : Controlled P w d D) (gap : 3*d ≤ |w.re-z.re|)
    (hfz : ∀ s ∈ Icc a b, Far D (P z) s) (hfw : ∀ s ∈ Icc a b, Far D (P w) s)
    (hm : mark P D z w ∉ Icc a b)
    (hx : x ∈ Icc a b) (hc : weightAt P z x ≤ weightAt P w x) (hy : y ∈ Icc a b) :
    weightAt P z y ≤ (Real.exp (-d*(y-a)) + Real.exp (-d*(b-y))) * weightAt P w y := by
  have cmp (t : ℝ) (ht : t ∈ Icc a b) : weightAt P z t ≤ weightAt P w t := by
    by_contra! ht'
    have hne : P z ≠ 0 := by
      intro he
      have hh := (weight_nonneg _ _ _).trans_lt ht'
      simp [weightAt,he] at hh
    obtain ⟨s,hs,hs'⟩ := isPreconnected_Icc.intermediate_value₂ hx ht
      (weight_cont P z).continuousOn (weight_cont P w).continuousOn hc ht'.le
    have cs : Crossing P D z w s := ⟨hfz s hs, hfw s hs, hs', weight_pos hD hne (hfz s hs)⟩
    exact hm (crossing_eq_mark hd hz hw gap cs ▸ hs)
  rw [add_mul]
  rcases le_total z.re w.re with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at gap
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
    have hs := decay hz hw (hfz a ha) (hfw y hy) (cmp a ha)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
          exact mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr hy.1))
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)] at hs
    exact hs.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_nonneg _) (weight_nonneg _ _ _)))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at gap
    have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
    have hs := decay hz hw (hfz b hb) (hfw y hy) (cmp b hb)
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.2)]
          have hp := mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr hy.2)
          linarith)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.2)] at hs
    exact hs.trans (le_add_of_nonneg_left
      (mul_nonneg (Real.exp_nonneg _) (weight_nonneg _ _ _)))

end NonnegativeControl.GrowthCut
