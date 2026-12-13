module

public import Crossings.Inflections.Roots
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Sharpness in this family. Once D has a positive value and positive slope,
it can reach zero at most once to the right. For m = 26,...,29 use a supporting
tangent to certify positivity in the narrow transition region. -/

noncomputable section
namespace NodeReliability
open Set

private theorem secant {f g : ℝ → ℝ} (hg : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, f b - f a = (b-a)*g t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn (fun t _ => hg t)
  exact ⟨t, ht, by rw [mul_comm, (eq_div_iff (sub_pos.mpr hab).ne').mp he]⟩

private theorem down {f g : ℝ → ℝ} (hg : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (hab : a < b) (h : f b < f a) :
    ∃ t ∈ Ioo a b, g t < 0 := by
  obtain ⟨t, ht, he⟩ := secant hg hab
  exact ⟨t, ht, neg_of_mul_neg_right (he ▸ sub_neg.mpr h : (b-a)*g t < 0) (sub_pos.mpr hab).le⟩

private theorem no_pair_after {m : ℕ} (hm : 3 ≤ m) {z x y : ℝ} (hz : 0 < z)
    (hpos : D m z > 0) (hs : 0 < slope m z)
    (hx : z < x) (hxy : x < y) (ex : D m x = 0) (ey : D m y = 0) : False := by
  obtain ⟨u, hu, hsu⟩ := down (hasSlope hm) hx (ex.trans_lt hpos)
  obtain ⟨v, hv, hsv⟩ := exists_hasDerivAt_eq_zero hxy (D_cont m).continuousOn
    (ex.trans ey.symm) (fun t _ => hasSlope hm t)
  obtain ⟨s, hs', hss⟩ := down (hasAccel hm) hu.1 (hsu.trans hs)
  obtain ⟨t, ht, htt⟩ := secant (hasAccel hm) (hu.2.trans hv.1)
  have hn := accel_right hm (hz.trans hs'.1) (hs'.2.trans ht.1) hss.le
  linarith only [htt, hsv, hsu, mul_neg_of_pos_of_neg (sub_pos.mpr (hu.2.trans hv.1)) hn]

private theorem initial {m : ℕ} (hm : 3 ≤ m) {q z : ℝ} (hq : 0 < q)
    (hqz : q ≤ z) (hz : z ≤ 2/3)
    (hb : 0 < (m:ℝ) + (m:ℝ)*((m:ℝ)+2)*z - ((m:ℝ)+2)*((m:ℝ)+3)*z^2) :
    0 < D m q := by
  have hz' := hq.trans_le hqz
  have hp : 0 < m := by omega
  have h : 0 < (m:ℝ) + (m:ℝ)*((m:ℝ)+2)*q - ((m:ℝ)+2)*((m:ℝ)+3)*q^2 := by
    apply pos_of_mul_pos_right _ hz'.le
    have nn : 0 ≤ z - q := sub_nonneg.mpr hqz
    have he : 0 ≤ (z-q)*((m:ℝ)+((m:ℝ)+2)*((m:ℝ)+3)*z*q) := by positivity
    linarith only [he, mul_pos hq hb]
  unfold D
  exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos (by positivity) h)

private theorem firstPart {m : ℕ} (hm : 4 ≤ m) {q : ℝ} (hq : 0 < q) (hb : q ≤ 2/3) :
    0 < D m q := by
  apply initial (by omega) hq hb le_rfl
  have hh : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  nlinarith

private theorem supporting {m : ℕ} (hm : 3 ≤ m) {s x z : ℝ}
    (hs : 0 < s) (hsz : s < z) (hx : 0 < x) (hxz : x ≤ z) (hb : 0 < bend m z) :
    D m s + (x-s)*slope m s ≤ D m x := by
  have hpos : ∀ t, 0 < t → t < z → 0 < accel m t := by
    intro t ht ht'
    have h : 0 < bend m t := by
      by_contra! hn
      exact (bend_right hm ht ht' hn).not_ge hb.le
    have hp : 0 < m := by omega
    unfold accel
    positivity
  have inc : ∀ a b, 0 < a → a < b → b ≤ z → slope m a < slope m b := by
    intro a b ha hab hb'
    obtain ⟨t, ht, et⟩ := secant (hasAccel hm) hab
    exact sub_pos.mp (et.symm ▸ mul_pos (sub_pos.mpr hab) (hpos t (ha.trans ht.1)
      (ht.2.trans_le hb')) : 0 < slope m b - slope m a)
  rcases lt_trichotomy s x with h | rfl | h
  · obtain ⟨u, hu, eu⟩ := secant (hasSlope hm) h
    linarith only [eu, mul_lt_mul_of_pos_left (inc s u hs hu.1 (hu.2.le.trans hxz)) (sub_pos.mpr h)]
  · simp
  · obtain ⟨u, hu, eu⟩ := secant (hasSlope hm) h
    linarith only [eu, mul_lt_mul_of_pos_left (inc u s (hx.trans hu.1) hu.2 hsz.le) (sub_pos.mpr h)]

private theorem transition {m : ℕ} (lo : 26 ≤ m) (hi : m ≤ 29) {q : ℝ} (hq : 0 < q)
    (hu : q ≤ 7/10) : 0 < D m q := by
  by_cases hb : q ≤ 2/3
  · exact firstPart (by omega) hq hb
  have hz : 0 < bend m (7/10) := by interval_cases m <;> norm_num [bend]
  have hh := supporting (by omega : 3 ≤ m) (by norm_num : (0:ℝ) < 11/16) (by norm_num) hq hu hz
  apply lt_of_lt_of_le _ hh
  interval_cases m <;> norm_num [D, slope] <;> linarith

set_option maxHeartbeats 800000 in
private theorem pivot {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 29) :
    ∃ z : ℝ, 0 < z ∧ 0 < slope m z ∧ ∀ q, 0 < q → q ≤ z → 0 < D m q := by
  by_cases h : m ≤ 7
  · refine ⟨2/5, by norm_num, ?_, fun q hq hq' => initial hm hq hq' (by norm_num) ?_⟩
    · interval_cases m <;> norm_num [slope]
    · interval_cases m <;> norm_num
  by_cases h' : m ≤ 25
  · refine ⟨2/3, by norm_num, ?_, fun _ hq hq' => firstPart (by omega) hq hq'⟩
    interval_cases m <;> norm_num [slope]
  refine ⟨7/10, by norm_num, ?_, fun _ hq hq' => transition (by omega) hu hq hq'⟩
  interval_cases m <;> norm_num [slope]

theorem small_no_pair {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 29) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (ex : D m x = 0) (ey : D m y = 0) : False := by
  have hy := hx.trans hxy
  by_cases ht : 3 ≤ m
  · obtain ⟨z, hz, hs, hp⟩ := pivot ht hu
    have hzx : z < x := lt_of_not_ge fun h => (hp x hx h).ne' ex
    exact no_pair_after ht hz (hp z hz le_rfl) hs hzx hxy ex ey
  have hn : 0 < y-x := sub_pos.mpr hxy
  have h₁ : 0 < (y-x)*(y+x) := by positivity
  have h₂ : 0 < (y-x)*x^2*y^2 := by positivity
  interval_cases m <;> norm_num [D] at ex ey
  · linarith only [ex, ey, h₁]
  · linarith only [congrArg (· * y^2) ex, congrArg (· * x^2) ey, h₁, h₂]

end NodeReliability
