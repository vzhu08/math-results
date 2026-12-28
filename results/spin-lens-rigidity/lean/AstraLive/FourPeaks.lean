import AstraLive.PeakPairs
import AstraLive.Peaks

namespace SpectralGeometry.Spin
open Real
variable {n a b c d k j : ℤ}

private lemma slot (hn : 1 < n) (hk : IsCoprime k n) (hp : a*k = 1+n*j)
    (hb : IsCoprime b n) (hnc : ¬ same n a b) (he : b ≡ a [ZMOD 2])
    (hd : ¬ b ≡ 2*a [ZMOD n]) :
    ∃ t : ℤ, 2 ≤ t ∧ 2*t < n ∧ same n (b*k) t ∧
      -((-1:ℝ)^j) * cs n (b*k) ≤ cs n t ∧
      (t = 2 → -((-1:ℝ)^j) * cs n (b*k) ≤ 0) := by
  obtain ⟨t,ht,ht',ht'',hr,hm⟩ := centered hn (hb.mul_left hk)
  have hne : t ≠ 1 := by
    rintro rfl
    have h : same n (a*k) 1 := .inl (Int.modEq_iff_dvd.mpr ⟨-j,by linear_combination -hp⟩)
    exact hnc (same.cancel hk (h.trans (same.symm hr)))
  have h₂ : 2*t < n := by
    by_contra! h
    have := ht'' (by omega)
    omega
  refine ⟨t,by omega,h₂,hr,?_,?_⟩
  · apply (le_abs_self _).trans
    rw [abs_mul,abs_neg,hm]
    simp
  rintro rfl
  rcases hr with h|h
  · apply (hd _).elim
    have hh : b*k ≡ 2*a*k [ZMOD n] := by
      rw [mul_assoc]
      apply h.trans
      exact Int.modEq_iff_dvd.mpr ⟨2*j,by linear_combination 2*hp⟩
    rw [Int.modEq_iff_dvd, ← sub_mul] at hh
    exact Int.modEq_iff_dvd.mpr (hk.symm.dvd_of_dvd_mul_right hh)
  obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp h.symm
  have he' := Int.modEq_iff_dvd.mp (he.mul_right k)
  have ho : Odd (n*(j+l)) := by
    have hmod : 2 ∣ a*k+b*k := by omega
    rw [mul_add,show n*j = a*k-1 by omega,← hl]
    exact ⟨(a*k+b*k)/2,by omega⟩
  have hj := (Int.odd_mul.mp ho).2
  rw [show b*k = -2+n*l by omega,cs_period (by omega),cs_neg,neg_mul,
    ← mul_assoc,← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),hj.neg_one_zpow]
  linarith [cs_pos (by norm_num : (0:ℤ)<2) (le_of_lt h₂)]

private lemma triple {a b c : ℤ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hna : 2*a < n) (hnb : 2*b < n)
    (hnc : 2*c < n) : cs n a + cs n b + cs n c < cs n 1 := by
  have aux {x y z : ℤ} (hx : 3 ≤ x) (hy : x < y) (hz : y < z) (hn : 2*z < n) :
      cs n x + cs n y + cs n z < cs n 1 := by
    simpa only [cs,angle,Int.cast_one,mul_one] using peak_bound hx hy hz hn
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · exact aux ha h h' hnc
    rcases lt_or_gt_of_ne hac with h''|h''
    · linarith [aux ha h'' h' hnb]
    linarith [aux hc h'' h hnb]
  rcases lt_or_gt_of_ne hac with h'|h'
  · linarith [aux hb h h' hnc]
  rcases lt_or_gt_of_ne hbc with h''|h''
  · linarith [aux hb h'' h' hna]
  linarith [aux hc h'' h hna]

private lemma small_other {t : ℤ} {v : ℝ} (ht : 2 ≤ t) (hn : 2*t < n)
    (hm : v ≤ cs n t) (hz : t = 2 → v ≤ 0) : 2*v < cs n 1 := by
  rcases ht.eq_or_lt with ht|ht
  · have hp := cs_pos one_pos (by omega : 2*1 ≤ n)
    linarith [hz ht.symm]
  have hb : 2 * cs n t < cs n 1 := by
    simpa only [cs,angle,Int.cast_one,mul_one] using second_bound (by omega : 3 ≤ t) hn
  linarith

private lemma distinct_centers {s t : ℤ} (hk : IsCoprime k n)
    (ha : same n (a*k) s) (hb : same n (b*k) t) (hd : ¬ same n a b) : s ≠ t := by
  rintro rfl
  exact hd (same.cancel hk (ha.trans hb.symm))

theorem forced (hn : 1 < n) (ha : IsCoprime a n) (hb : IsCoprime b n)
    (hc : IsCoprime c n) (hd : IsCoprime d n)
    (hab : ¬ same n a b) (hac : ¬ same n a c) (had : ¬ same n a d)
    (hbc : ¬ same n b c) (hbd : ¬ same n b d) (hcd : ¬ same n c d)
    (pb : b ≡ a [ZMOD 2]) (pc : c ≡ a [ZMOD 2]) (pd : d ≡ a [ZMOD 2])
    (he : ∀ k : ℤ, cs n (a*k) + cs n (b*k) + cs n (c*k) + cs n (d*k) = 0) :
    8 < n ∧ (b ≡ 2*a [ZMOD n] ∨ c ≡ 2*a [ZMOD n] ∨ d ≡ 2*a [ZMOD n]) := by
  obtain ⟨k,_,hk,hk'⟩ := peak_index ha
  have hn' : 8 < n := by
    have aux {u : ℤ} (hu : IsCoprime u n) (h : ¬ same n a u) :
        ∃ t : ℤ, 2 ≤ t ∧ 2*t < n ∧ same n (u*k) t := by
      obtain ⟨t,ht,ht',ht'',hr,_⟩ := centered hn (hu.mul_left hk)
      have hne : t ≠ 1 := by
        rintro rfl
        exact h (same.cancel hk ((show same n (a*k) 1 from .inl hk').trans (same.symm hr)))
      exact ⟨t,by omega,by by_contra! h; have := ht'' (by omega); omega,hr⟩
    obtain ⟨x,hx,hx',hxs⟩ := aux hb hab
    obtain ⟨y,hy,hy',hys⟩ := aux hc hac
    obtain ⟨z,hz,hz',hzs⟩ := aux hd had
    have hxy := distinct_centers hk hxs hys hbc
    have hxz := distinct_centers hk hxs hzs hbd
    have hyz := distinct_centers hk hys hzs hcd
    omega
  refine ⟨hn',?_⟩
  by_contra! h
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp hk'.symm
  have hp : a*k = 1+n*j := by omega
  obtain ⟨x,hx,hx',hxs,hxm,hxz⟩ := slot hn hk hp hb hab pb h.1
  obtain ⟨y,hy,hy',hys,hym,hyz⟩ := slot hn hk hp hc hac pc h.2.1
  obtain ⟨z,hz,hz',hzs,hzm,hzz⟩ := slot hn hk hp hd had pd h.2.2
  have eq : -((-1:ℝ)^j) * cs n (b*k) + -((-1:ℝ)^j) * cs n (c*k) +
      -((-1:ℝ)^j) * cs n (d*k) = cs n 1 := by
    have hh := he k
    rw [hp,cs_period (by omega)] at hh
    have hsq : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
      exact Even.neg_one_zpow ⟨j,rfl⟩
    linear_combination - ((-1:ℝ)^j) * hh + cs n 1 * hsq
  have xb := small_other hx hx' hxm hxz
  have yb := small_other hy hy' hym hyz
  have zb := small_other hz hz' hzm hzz
  have h₁ : 3 ≤ x := by by_contra! h; linarith [hxz (by omega)]
  have h₂ : 3 ≤ y := by by_contra! h; linarith [hyz (by omega)]
  have h₃ : 3 ≤ z := by by_contra! h; linarith [hzz (by omega)]
  have hu := triple h₁ h₂ h₃ (distinct_centers hk hxs hys hbc)
    (distinct_centers hk hxs hzs hbd) (distinct_centers hk hys hzs hcd) hx' hy' hz'
  linarith

end SpectralGeometry.Spin
