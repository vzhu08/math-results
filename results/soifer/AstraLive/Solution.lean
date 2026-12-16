import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace ThreeChords

theorem choose (s L R l r : ℝ) (hs : 0 < s) (hφ : 1 + 1 / s < s) (hlr : l < r) :
    max L (1 - s*r) + 1 / s < min R (s*(1-l)) ↔
    ∃ x z : ℝ, L < x ∧ x + 1/s < R ∧ l < z ∧ z < r ∧
      1 < x+s*z ∧ x+s*z < s-1/s := by
  constructor
  · intro h
    have mid (u v : ℝ) (huv : u < v) : ∃ y : ℝ, u < y ∧ y < v := by
      refine ⟨(u + v) / 2, ?_, ?_⟩ <;> linarith only [huv]
    obtain ⟨x, hx, hx'⟩ := mid _ _ (lt_sub_iff_add_lt.mpr h)
    obtain ⟨hLx, hrx⟩ := max_lt_iff.mp hx
    obtain ⟨hxR, hxl⟩ := lt_min_iff.mp (lt_sub_iff_add_lt.mp hx')
    have hgap : max (l*s) (1-x) < min (r*s) (s-1/s-x) := by
      rw [mul_comm l s, mul_comm r s]
      rw [mul_sub, mul_one] at hxl
      refine max_lt ?_ ?_
      · refine lt_min (mul_lt_mul_of_pos_left hlr hs) ?_
        linarith only [hxl]
      · refine lt_min ?_ ?_
        · linarith only [hrx]
        · linarith only [hφ]
    obtain ⟨y, hy, hy'⟩ := mid _ _ hgap
    obtain ⟨hly, hylo⟩ := max_lt_iff.mp hy
    obtain ⟨hyr, hyhi⟩ := lt_min_iff.mp hy'
    refine ⟨x, y/s, hLx, hxR, (lt_div_iff₀ hs).mpr hly,
      (div_lt_iff₀ hs).mpr hyr, ?_⟩
    rw [mul_comm s (y/s), div_mul_cancel₀ _ hs.ne']
    constructor
    · linarith only [hylo]
    · linarith only [hyhi]
  · rintro ⟨x, z, hLx, hxR, hlz, hzr, hlo, hhi⟩
    have hleft : max L (1-s*r) < x := by
      refine max_lt hLx ?_
      linarith only [hlo, mul_lt_mul_of_pos_left hzr hs]
    have hright : x + 1/s < min R (s*(1-l)) := by
      refine lt_min hxR ?_
      rw [mul_sub, mul_one]
      linarith only [hhi, mul_lt_mul_of_pos_left hlz hs]
    exact lt_sub_iff_add_lt.mp (hleft.trans (lt_sub_iff_add_lt.mpr hright))

theorem project (s a c e w x z L R l r : ℝ)
    (hs : 0 < s) (hφ : 1 + 1/s < s)
    (ha : 0 < a) (hc : 1 ≤ c) (hac : a*c ≤ a*a-1)
    (he : 0 ≤ e) (hw : 1/s < w) (hfit : e+a*w ≤ 1)
    (hz : x+a*z=(a+1)*e+a*c*w)
    (hL : L ≤ x) (hR : x+w ≤ R) (hlr : l ≤ r)
    (hl : (a+1)*(x+s*l) ≤ (s+1)*(x+a*z))
    (hr : (s+1)*(x+w+a*z) ≤ (a+1)*(x+w+s*r)) :
    max L (1-s*r) + 1/s < min R (s*(1-l)) := by
  have hap : 0 < a+1 := by linarith only [ha]
  have hsp : 0 < s+1 := by linarith only [hs]
  have hw0 : 0 < w := lt_trans (one_div_pos.mpr hs) hw
  have hlow : a*w ≤ a*c*w := by
    have h := mul_le_mul_of_nonneg_left hc ha.le
    rw [mul_one] at h
    exact mul_le_mul_of_nonneg_right h hw0.le
  have hupp : a*c*w ≤ (a*a-1)*w :=
    mul_le_mul_of_nonneg_right hac hw0.le
  have hsw : 1 + 1/s < (s+1)*w := by
    calc
      1 + 1/s = (s+1)*(1/s) := by
        rw [add_mul, one_mul, mul_comm s (1/s), div_mul_cancel₀ _ hs.ne']
      _ < (s+1)*w := mul_lt_mul_of_pos_left hw hsp
  have hL0 : x+a*z ≤ (a+1)*(1-w) := by
    calc
      x+a*z = (a+1)*e+a*c*w := hz
      _ ≤ (a+1)*e+(a*a-1)*w := add_le_add le_rfl hupp
      _ = (a+1)*(e+a*w-w) := by ring
      _ ≤ (a+1)*(1-w) :=
        mul_le_mul_of_nonneg_left (by linarith only [hfit]) hap.le
  have hR0 : (a+1)*w ≤ x+w+a*z := by
    calc
      (a+1)*w = a*w+w := by ring
      _ ≤ (a+1)*e+a*c*w+w := by
        linarith only [hlow, mul_nonneg hap.le he]
      _ = x+w+a*z := by
        rw [← hz]
        ring
  have hxl : x+s*l ≤ (s+1)*(1-w) := by
    have h := hl.trans (mul_le_mul_of_nonneg_left hL0 hsp.le)
    rw [mul_left_comm (s+1) (a+1) (1-w)] at h
    exact le_of_mul_le_mul_left h hap
  have hxr : (s+1)*w ≤ x+w+s*r := by
    have h := (mul_le_mul_of_nonneg_left hR0 hsp.le).trans hr
    rw [mul_left_comm (s+1) (a+1) w] at h
    exact le_of_mul_le_mul_left h hap
  have hLR : L + 1/s < R := by
    linarith only [hL, hR, hw]
  have hLl : L + 1/s < s*(1-l) := by
    rw [mul_sub, mul_one] at hxl ⊢
    linarith only [hL, hxl, hsw]
  have hrR : 1-s*r + 1/s < R := by
    linarith only [hR, hxr, hsw]
  have hrl : 1-s*r + 1/s < s*(1-l) := by
    rw [mul_sub, mul_one]
    linarith only [hφ, mul_le_mul_of_nonneg_left hlr hs.le]
  exact lt_sub_iff_add_lt.mp
    (max_lt (lt_sub_iff_add_lt.mpr (lt_min hLR hLl))
      (lt_sub_iff_add_lt.mpr (lt_min hrR hrl)))

theorem turn (a b c d t Q : ℝ)
    (ht : t ≤ 1) (hb : t ≤ b) (hc : t ≤ c)
    (hC : t ≤ Q-c-d) (hD : t ≤ Q-b-a) (htot : Q < 4*t)
    (h1 : 1 < a+b) (h2 : 1 < c+d) :
    0 < b*c-(a-1)*(d-1) := by
  have hbp : 0 < b+(a-1) := by linarith only [h1]
  have hbm : 0 < b-(a-1) := by linarith only [ht, hb, hD, htot]
  have hcp : 0 < c+(d-1) := by linarith only [h2]
  have hcm : 0 < c-(d-1) := by linarith only [ht, hc, hC, htot]
  have hp : 0 < 2*(b*c-(a-1)*(d-1)) := by
    calc
      0 < (b+(a-1))*(c-(d-1)) + (b-(a-1))*(c+(d-1)) :=
        add_pos (mul_pos hbp hcm) (mul_pos hbm hcp)
      _ = 2*(b*c-(a-1)*(d-1)) := by ring
  linarith only [hp]

def tri (u v w : ℝ × ℝ) : ℝ :=
  (v.1-u.1)*(w.2-u.2)-(v.2-u.2)*(w.1-u.1)

theorem stretch (s x z k : ℝ) (hs : 1 < s) (hk : 1 < k)
    (hc : 1 < x+s*z) (hc' : x+s*z < s-1/s) :
    let A := (x, -s*k)
    let B := (x+1/s, -s*k)
    let C : ℝ × ℝ := (1,0)
    let D := (z, k)
    let E : ℝ × ℝ := (0,0)
    1 < tri A B C ∧ 1 < tri A B D ∧ 1 < tri A B E ∧
    1 < tri A C D ∧ 1 < tri A C E ∧ 1 < tri A D E ∧
    1 < tri B C D ∧ 1 < tri B C E ∧ 1 < tri B D E ∧ 1 < tri C D E := by
  have hs0 : 0 < s := by linarith only [hs]
  have hsne : s ≠ 0 := hs0.ne'
  have hk0 : 0 < k := by linarith only [hk]
  have hi : 0 < 1/s := one_div_pos.mpr hs0
  have grow {u : ℝ} (hu : 1 < u) : 1 < k*u := by
    have h := mul_lt_mul_of_pos_left hu hk0
    rw [mul_one] at h
    exact hk.trans h
  have hABD : 1 < 1+1/s := by linarith only [hi]
  have hACD : 1 < 1+s-(x+s*z) := by linarith only [hc', hi]
  have hBCD : 1 < 1+s-1/s-(x+s*z) := by linarith only [hc']
  have hBDE : 1 < (x+s*z)+1/s := by linarith only [hc, hi]
  dsimp only [tri]
  refine ⟨lt_of_lt_of_eq hk ?_,
    lt_of_lt_of_eq (grow hABD) ?_,
    lt_of_lt_of_eq hk ?_,
    lt_of_lt_of_eq (grow hACD) ?_,
    lt_of_lt_of_eq (grow hs) ?_,
    lt_of_lt_of_eq (grow hc) ?_,
    lt_of_lt_of_eq (grow hBCD) ?_,
    lt_of_lt_of_eq (grow hs) ?_,
    lt_of_lt_of_eq (grow hBDE) ?_,
    lt_of_lt_of_eq hk ?_⟩
  · field_simp [hsne] <;> ring
  · field_simp [hsne] <;> ring
  · field_simp [hsne] <;> ring
  · ring
  · ring
  · ring
  · field_simp [hsne] <;> ring
  · field_simp [hsne] <;> ring
  · field_simp [hsne] <;> ring
  · ring

end ThreeChords
