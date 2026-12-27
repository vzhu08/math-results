import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Real
noncomputable section
namespace LogMoment

namespace Shape

private def g (r u : ℝ) : ℝ :=
  (1+r)*u - 1 - exp ((r-1)*u) + 2*exp (-u)
private def j (r u : ℝ) : ℝ :=
  1+r - (r-1)*exp ((r-1)*u) - 2*exp (-u)
private def k (r u : ℝ) : ℝ :=
  2*exp (-u) - (r-1)^2*exp ((r-1)*u)

private lemma deriv_g (r u : ℝ) : HasDerivAt (g r) (j r u) u := by
  have hi := hasDerivAt_id' u
  have he := ((hi.const_mul (1+r)).sub_const 1).sub (hi.const_mul (r-1)).exp
  convert he.add (hi.neg.exp.const_mul 2) using 1
  · rfl
  · simp only [j,Pi.neg_apply]
    ring

private lemma deriv_j (r u : ℝ) : HasDerivAt (j r) (k r u) u := by
  have hi := hasDerivAt_id' u
  have he := (hasDerivAt_const u (1+r)).sub ((hi.const_mul (r-1)).exp.const_mul (r-1))
  convert he.sub (hi.neg.exp.const_mul 2) using 1
  · rfl
  · simp only [k,Pi.neg_apply]
    ring

private lemma g_zero (r : ℝ) : g r 0 = 0 := by
  simp [g]
  ring

private lemma j_zero (r : ℝ) : j r 0 = 0 := by
  simp only [j,mul_zero,neg_zero,exp_zero,mul_one]
  ring

private lemma k_anti {r : ℝ} (hr : 1 < r) : StrictAnti (k r) := by
  intro a b hab
  have he := exp_lt_exp.mpr (neg_lt_neg hab)
  have he' := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (sub_pos.mpr hr))
  unfold k
  linarith only [he, mul_le_mul_of_nonneg_left he'.le (sq_nonneg (r-1))]

/-- A quadratic lower estimate suffices to locate one negative value. -/
private lemma negative_g {r : ℝ} (hr : 1 < r) : ∃ u, 0 < u ∧ g r u < 0 := by
  have hd := sub_pos.mpr hr
  have hp : 0 < 1+r := by linarith
  let u := 4*(1+r)/(r-1)^2
  have hu : 0 < u := by unfold u; positivity
  have he : u*(r-1)^2 = 4*(1+r) := div_mul_cancel₀ _ (by positivity)
  have ht := mul_pos hd hu
  have h1 := mul_self_le_mul_self (show 0 ≤ (r-1)*u/2+1 by linarith only [ht])
    (add_one_le_exp ((r-1)*u/2))
  rw [← exp_add, add_halves] at h1
  have h2 := exp_monotone (show -u ≤ 0 by linarith only [hu])
  rw [exp_zero] at h2
  refine ⟨u,hu,?_⟩
  unfold g
  linarith only [h1,h2,ht,congrArg (fun x : ℝ => x*u) he]

section MeanValue

variable {f v : ℝ → ℝ} {a b : ℝ}

private lemma cont (hd : ∀ u, HasDerivAt f (v u) u) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt

private lemma increment (hd : ∀ u, HasDerivAt f (v u) u) (hab : a < b) :
    ∃ t ∈ Ioo a b, f b - f a = v t * (b-a) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f v hab (cont hd).continuousOn
    (fun x _ => hd x)
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

private lemma rising (hd : ∀ u, HasDerivAt f (v u) u) (hab : a < b)
    (hv : ∀ t, a < t → t < b → 0 < v t) : f a < f b := by
  obtain ⟨t,ht,he⟩ := increment hd hab
  exact sub_pos.mp (he.symm ▸ mul_pos (hv t ht.1 ht.2) (sub_pos.mpr hab))

private lemma falling (hd : ∀ u, HasDerivAt f (v u) u) (hab : a < b)
    (hv : ∀ t, a < t → t < b → v t < 0) : f b < f a := by
  obtain ⟨t,ht,he⟩ := increment hd hab
  apply sub_neg.mp
  rw [he]
  exact mul_neg_of_neg_of_pos (hv t ht.1 ht.2) (sub_pos.mpr hab)

private lemma negative_deriv (hd : ∀ u, HasDerivAt f (v u) u)
    (h0 : f 0 = 0) (hn : ∃ u, 0 < u ∧ f u < 0) :
    ∃ u, 0 < u ∧ v u < 0 := by
  obtain ⟨u,hu,hn⟩ := hn
  obtain ⟨t,ht,he⟩ := increment hd hu
  refine ⟨t,ht.1,?_⟩
  by_contra! h
  have he' := mul_nonneg h (sub_pos.mpr hu).le
  linarith only [he,he',hn,h0]

/-- A single change of derivative from positive to negative gives a
single positive root, provided a negative value is attained. -/
private lemma turn (hd : ∀ u, HasDerivAt f (v u) u) (h0 : f 0 = 0)
    (hn : ∃ u, 0 < u ∧ f u < 0) {m : ℝ} (hm : 0 < m)
    (hup : ∀ u, 0 < u → u < m → 0 < v u) (hdn : ∀ u, m < u → v u < 0) :
    ∃ w, 0 < w ∧ f w = 0 ∧ (∀ u, 0 < u → u < w → 0 < f u) ∧
      (∀ u, w < u → f u < 0) := by
  have hpos : ∀ u, 0 < u → u ≤ m → 0 < f u := by
    intro u hu hum
    have h := rising hd hu fun t ht ht' => hup t ht (ht'.trans_le hum)
    exact h0 ▸ h
  have hdec : ∀ {x y}, m ≤ x → x < y → f y < f x := by
    intro x y hx hxy
    exact falling hd hxy fun t h _ => hdn t (lt_of_le_of_lt hx h)
  obtain ⟨b,hb,hneg⟩ := hn
  have hmb : m ≤ b := le_of_not_gt fun h => (hpos b hb h.le).not_ge hneg.le
  obtain ⟨w,hw,hzero⟩ := intermediate_value_Ioo' hmb (cont hd).continuousOn
    (show (0:ℝ) ∈ Ioo (f b) (f m) from ⟨hneg,hpos m hm le_rfl⟩)
  refine ⟨w,hm.trans hw.1,hzero,?_,?_⟩
  · intro u hu huw
    rcases le_total u m with hum | hmu
    · exact hpos u hu hum
    · exact hzero ▸ hdec hmu huw
  · intro u hwu
    exact hzero ▸ hdec hw.1.le hwu

end MeanValue

private lemma large {r : ℝ} (hr : 1 < r) (hk : k r 0 ≤ 0) (u : ℝ) (hu : 0 < u) :
    g r u < 0 := by
  have hj : ∀ t, 0 < t → j r t < 0 := by
    intro t ht
    have h := falling (deriv_j r) ht fun x hx _ => (k_anti hr hx).trans_le hk
    rwa [j_zero] at h
  have h := falling (deriv_g r) hu fun t ht _ => hj t ht
  rwa [g_zero] at h

private lemma small {r : ℝ} (hr : 1 < r) (hk : 0 < k r 0) :
    ∃ w, 0 < w ∧ g r w = 0 ∧ (∀ u, 0 < u → u < w → 0 < g r u) ∧
      (∀ u, w < u → g r u < 0) := by
  have hg := negative_g hr
  have hj := negative_deriv (deriv_g r) (g_zero r) hg
  obtain ⟨b,hb,hb'⟩ := negative_deriv (deriv_j r) (j_zero r) hj
  have hcont : Continuous (k r) := by unfold k; fun_prop
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' hb.le hcont.continuousOn
    (show (0:ℝ) ∈ Ioo (k r b) (k r 0) from ⟨hb',hk⟩)
  have hu : ∀ u, 0 < u → u < t → 0 < k r u := by
    intro u _ hut
    exact ht' ▸ k_anti hr hut
  have hd : ∀ u, t < u → k r u < 0 := by
    intro u htu
    exact ht' ▸ k_anti hr htu
  obtain ⟨m,hm,_,hup,hdn⟩ := turn (deriv_j r) (j_zero r) hj ht.1 hu hd
  exact turn (deriv_g r) (g_zero r) hg hm hup hdn

private lemma left_side {r : ℝ} (hr : 1 < r) (hk : 0 < k r 0) (u : ℝ) (hu : u < 0) :
    0 < g r u := by
  have hj : ∀ t, t < 0 → j r t < 0 := by
    intro t ht
    have h := rising (deriv_j r) ht fun x _ hx => hk.trans (k_anti hr hx)
    rwa [j_zero] at h
  have h := falling (deriv_g r) hu fun t _ ht => hj t ht
  rwa [g_zero] at h

end Shape

open Shape in
theorem threshold_shape (r : ℝ) (hr : 1 < r) :
    let H := fun q : ℝ => (1 + r) * q * Real.log q - q - q ^ r + 2
    ∃ R : ℝ,
      ((1 + Real.sqrt 2 ≤ r ∧ R = 1) ∨
       (r < 1 + Real.sqrt 2 ∧ 1 < R ∧ H R = 0 ∧
        ∀ x : ℝ, 1 < x → H x = 0 → x = R)) ∧
      (1 < R → ∀ q : ℝ, 0 < q → q ≤ R → 0 ≤ H q) ∧
      (∀ q : ℝ, R < q → H q < 0) := by
  intro H
  have factor : ∀ q, 0 < q → H q = q * g r (log q) := by
    intro q hq
    have hpow : q ^ r = q * exp ((r-1)*log q) := by
      rw [rpow_def_of_pos hq, show log q * r = log q + (r-1)*log q by ring,
        exp_add, exp_log hq]
    have he : q * exp (-log q) = 1 := by
      simpa only [exp_log hq,add_neg_cancel,exp_zero] using
        (exp_add (log q) (-log q)).symm
    unfold H g
    rw [hpow]
    linarith only [he]
  have hzero : k r 0 = 2 - (r-1)^2 := by simp [k]
  have hsq := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rcases le_or_gt (1 + sqrt 2) r with hl | hs
  · have hk : k r 0 ≤ 0 := by
      have h := mul_self_le_mul_self (sqrt_nonneg 2)
        (show sqrt 2 ≤ r-1 by linarith only [hl])
      linarith only [hzero,h,hsq]
    refine ⟨1,.inl ⟨hl,rfl⟩,fun h => (lt_irrefl _ h).elim,?_⟩
    intro q hq
    have hp := zero_lt_one.trans hq
    rw [factor q hp]
    exact mul_neg_of_pos_of_neg hp (large hr hk _ (log_pos hq))
  have hk : 0 < k r 0 := by
    have h := mul_self_lt_mul_self (sub_pos.mpr hr).le
      (show r-1 < sqrt 2 by linarith only [hs])
    linarith only [hzero,h,hsq]
  obtain ⟨w,hw,hw0,hup,hdn⟩ := small hr hk
  have hw' : 1 < exp w := by simpa only [exp_zero] using exp_lt_exp.mpr hw
  have hR : H (exp w) = 0 := by
    rw [factor _ (exp_pos w),log_exp,hw0,mul_zero]
  refine ⟨exp w,.inr ⟨hs,hw',hR,?_⟩,?_,?_⟩
  · intro x hx he
    have hp := zero_lt_one.trans hx
    rw [factor _ hp] at he
    have hx0 := (mul_eq_zero.mp he).resolve_left hp.ne'
    rcases lt_trichotomy (log x) w with h | h | h
    · exact ((hup _ (log_pos hx) h).ne' hx0).elim
    · exact (exp_log hp).symm.trans (congrArg exp h)
    · exact ((hdn _ h).ne hx0).elim
  · intro _ q hq hle
    have hu := log_le_log hq hle
    rw [log_exp] at hu
    rw [factor _ hq]
    apply mul_nonneg hq.le
    rcases lt_trichotomy (log q) 0 with h | h | h
    · exact (left_side hr hk _ h).le
    · rw [h,g_zero]
    · rcases hu.eq_or_lt with hu | hu
      · rw [hu,hw0]
      · exact (hup _ h hu).le
  · intro q hq
    have hp := (exp_pos w).trans hq
    have hu := log_lt_log (exp_pos w) hq
    rw [log_exp] at hu
    rw [factor _ hp]
    exact mul_neg_of_pos_of_neg hp (hdn _ hu)

end LogMoment
end
