import AstraLive.GrowthAnchor
import AstraLive.GrowthThreshold
import AstraLive.GrowthCuts

namespace NonnegativeControl
open Set

lemma focus_mode (S : Finset ℂ) (n : ℕ) {W R η : ℝ} (hR : 0 < R)
    (hη : 0 < η)
    (hwidth : ∀ w ∈ S, w.im = 0 → ∀ z ∈ S, w.re = z.re → 0 ≤ z.im → z.im ≤ W) :
    ∃ (N : ℕ) (H d : ℝ), 0 < H ∧ 0 < d ∧ ∀ (P : ℂ → Polynomial ℂ),
      (∀ z ∈ S, (P z).natDegree ≤ n) → ∃ F : Finset ℝ, F.card ≤ N ∧
      ∀ f : ℝ → ℝ, (∀ t : ℝ, (f t : ℂ) = ∑ z ∈ S, Complex.exp (z*t) * (P z).eval (t:ℂ)) →
      (∃ t, f t ≠ 0) → ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a (b+H), 0 ≤ f t) →
      (∀ x ∈ F, x < a-H ∨ b+H < x) → ∃ u : ℂ, Focus S P W R η d a b u := by
  classical
  obtain ⟨c,hc,hc₀,hsep⟩ := thresholds S (W := W) hη
  obtain ⟨D,K,R',hD,hK,hR',hanchor⟩ := growth_anchor S n
  obtain ⟨N,H,d,hH,hd,hcut⟩ := growth_cuts S n c (hR.trans_le (le_max_left R R'))
  obtain ⟨r,hr,hsmall,hc'⟩ := buffer S c (K := K) hc hη hd
  refine ⟨N,H+r+D,d,by positivity,hd,?_⟩
  intro P hP
  obtain ⟨F,hF,hF'⟩ := hcut P hP
  refine ⟨F,hF,?_⟩
  intro f hf hn a b hab hp havoid
  obtain ⟨hfar,heq,hdiff⟩ := hF' (a-r) (b+r) (by linarith)
    (fun x hx => (havoid x hx).imp (by intro; linarith) (by intro; linarith))
  have hext (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Icc (a-r) (b+r) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ha := hext a (left_mem_Icc.mpr hab)
  obtain ⟨w,hw,hw₀,hwpos,hbound⟩ := hanchor P hP f hf hn a
    (fun t ht => hp _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (fun z hz v hv => (le_max_right _ _).trans (hfar z hz a ha v hv))
  have hwne : P w ≠ 0 := by
    intro hh
    simp [weightAt,hh] at hwpos
  have hother (z) (hz : z ∈ S) (hne : z.re ≠ w.re) :
      weightAt P z a ≤ weightAt P w a := by
    by_contra! hlt
    have hh := hdiff w hw z hz (Ne.symm hne) a ha hlt.le a ha
    have ha' : Real.exp (-d*(a-(a-r))) + Real.exp (-d*(b+r-a)) ≤
        2 * Real.exp (-d*r) := by
      rw [show a-(a-r)=r by ring,two_mul]
      exact add_le_add_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (by linarith) (by linarith))) _
    have he := hh.trans ((mul_le_mul_of_nonneg_right ha' (wt_nn P z a)).trans
      (mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)))
    rw [← mul_assoc] at he
    exact (mul_lt_of_lt_one_left hwpos hsmall).not_ge he
  let J := S.filter (fun z => z.re = w.re ∧ c z * weightAt P w a ≤ weightAt P z a)
  have hj : w ∈ J := Finset.mem_filter.mpr ⟨hw,rfl,by rw [hc₀ w hw₀,one_mul]⟩
  obtain ⟨u,hu,hmax⟩ := J.exists_max_image Complex.im ⟨w,hj⟩
  obtain ⟨hus,huw,hua⟩ := Finset.mem_filter.mp hu
  have hulo : 0 ≤ u.im := hw₀ ▸ hmax w hj
  have huhi := hwidth w hw hw₀ u hus huw.symm hulo
  have husc (t : ℝ) (ht : t ∈ Icc a b) :=
    (heq u hus w hw huw a ha t (hext t ht)).mp hua
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < weightAt P u t :=
    (mul_pos (hc u) (wt_pos_of_far hR hwne (fun v hv =>
      (le_max_left _ _).trans (hfar w hw t (hext t ht) v hv)))).trans_le (husc t ht)
  refine ⟨u,hus,hulo,huhi,fun z hz t ht v hv =>
    (le_max_left _ _).trans (hfar z hz t (hext t ht) v hv),hpos,?_⟩
  intro z hz hlt t ht
  have hnon := sub_nonneg.mpr huhi
  have htail := tail_pos d a b t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (husc t ht)
    (by positivity : 0 ≤ η * (W-u.im + tailWeight d a b t)))
  rw [← mul_assoc]
  apply le_trans (b := (if z.re = w.re then c z else
    Real.exp (-d*(t-(a-r))) + Real.exp (-d*(b+r-t))) * weightAt P w t)
  · split
    next he =>
      by_contra! hh
      have hz' := (heq z hz w hw he a ha t (hext t ht)).mpr hh.le
      exact hlt.not_ge (hmax z (Finset.mem_filter.mpr ⟨hz,he,hz'⟩))
    next he => exact hdiff z hz w hw he a ha (hother z hz he) t (hext t ht)
  apply mul_le_mul_of_nonneg_right _ (wt_nn P w t)
  split
  next he =>
    have hh := hsep u hus z hz hlt (hwidth w hw hw₀ z hz he.symm (hulo.trans hlt.le))
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail.le) hη.le) (hc u).le)
  next =>
    have hs : Real.exp (-d*(t-(a-r))) + Real.exp (-d*(b+r-t)) =
        Real.exp (-d*r) * tailWeight d a b t := by
      unfold tailWeight
      rw [mul_add,← Real.exp_add,← Real.exp_add]
      congr 2 <;> ring
    rw [hs, mul_right_comm η]
    exact mul_le_mul (hc' u hus) (le_add_of_nonneg_left hnon) htail.le (mul_pos hη (hc u)).le

end NonnegativeControl
