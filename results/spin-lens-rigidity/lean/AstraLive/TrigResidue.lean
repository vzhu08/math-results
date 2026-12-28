import AstraLive.LensBase

noncomputable section
namespace SpectralGeometry.Spin
open Real

variable {n a b k t : ℤ}

def cs (n a : ℤ) := (Real.sin (angle n a))⁻¹

lemma cs_neg (n a : ℤ) : cs n (-a) = -cs n a := by
  simp [cs, angle, neg_div]

lemma cs_period (hn : 0 < n) (a j : ℤ) :
    cs n (a+n*j) = (-1:ℝ)^j * cs n a := by
  have he : angle n (a+n*j) = angle n a + j*π := by
    unfold angle
    have h : (n:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [cs, he, sin_add_int_mul_pi, mul_inv, ← inv_zpow, inv_neg, inv_one, cs]

lemma cs_eq (hn : 0 < n) (h : a ≡ b [ZMOD 2*n]) : cs n a = cs n b := by
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h
  rw [show b = a+n*(2*j) by linear_combination hj,cs_period hn]
  rw [Even.neg_one_zpow (show Even (2*j) from ⟨j,two_mul _⟩), one_mul]

lemma cs_pos (ha : 0 < a) (hn : 2*a ≤ n) : 0 < cs n a := by
  have hn' : 0 < n := by omega
  have hp : (a:ℝ) < n := by exact_mod_cast (by omega : a < n)
  apply inv_pos.mpr
  apply sin_pos_of_pos_of_lt_pi
  · unfold angle
    positivity
  unfold angle
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<n)]
  exact mul_lt_mul_of_pos_left hp pi_pos

lemma cs_decreasing (ha : 0 < a) (hab : a < b) (hn : 2*b ≤ n) :
    cs n b < cs n a := by
  have hn' : 0 < n := by omega
  have hnr : (0:ℝ) < n := by positivity
  have hs : 0 < Real.sin (angle n a) := inv_pos.mp (cs_pos ha (by omega : 2*a ≤ n))
  rw [cs,cs, ← one_div, ← one_div]
  apply one_div_lt_one_div_of_lt hs
  apply Real.strictMonoOn_sin
  all_goals unfold angle
  · constructor
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · rw [div_le_div_iff₀ hnr (by norm_num : (0:ℝ)<2), mul_assoc, mul_comm (a:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 2*a ≤ n)) pi_pos.le
  · have hb : 0 < b := by omega
    constructor
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · rw [div_le_div_iff₀ hnr (by norm_num : (0:ℝ)<2), mul_assoc, mul_comm (b:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) pi_pos.le
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hab) pi_pos) hnr

lemma cs_abs_eq (hn : 0 < n) (h : a ≡ b [ZMOD n] ∨ a ≡ -b [ZMOD n]) :
    |cs n a| = |cs n b| := by
  have main {u v : ℤ} (hu : u ≡ v [ZMOD n]) : |cs n u| = |cs n v| := by
    obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp hu
    rw [show v = u+n*j by omega, cs_period hn, abs_mul]
    simp
  rcases h with h|h
  · exact main h
  simpa [cs_neg] using main h

lemma centered (hn : 1 < n) (ha : IsCoprime a n) :
    ∃ t : ℤ, 1 ≤ t ∧ 2*t ≤ n ∧ (2*t = n → n = 2) ∧
      (a ≡ t [ZMOD n] ∨ a ≡ -t [ZMOD n]) ∧ |cs n a| = cs n t := by
  have hp : 0 < n := by omega
  let u := a % n
  have hu : 0 ≤ u := Int.emod_nonneg _ hp.ne'
  have hu' : u < n := Int.emod_lt_of_pos _ hp
  have he : a ≡ u [ZMOD n] := by simp [Int.ModEq, u]
  have hnz : ¬ n ∣ a := by
    intro h
    have hd := ha.symm.dvd_of_dvd_mul_left (z := 1) (by simpa)
    exact (not_le.mpr hn) (Int.le_of_dvd one_pos hd)
  have h0 : u ≠ 0 := fun h => hnz (Int.dvd_of_emod_eq_zero h)
  obtain ⟨t,ht,ht',hr⟩ : ∃ t : ℤ, 1 ≤ t ∧ 2*t ≤ n ∧
      (a ≡ t [ZMOD n] ∨ a ≡ -t [ZMOD n]) := by
    by_cases hv : 2*u ≤ n
    · exact ⟨u,by omega,hv,.inl he⟩
    exact ⟨n-u,by omega,by omega,.inr (he.trans
      (Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩))⟩
  refine ⟨t,ht,ht',?_,hr,(cs_abs_eq hp hr).trans (abs_of_pos (cs_pos ht ht'))⟩
  intro ht''
  have hd : n ∣ a*2 := by
    rcases hr with hr|hr <;> obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp hr
    · exact ⟨1-2*j,by linear_combination ht'' - 2*hj⟩
    · exact ⟨-1-2*j,by linear_combination -ht'' - 2*hj⟩
  have := Int.le_of_dvd (by norm_num : (0:ℤ)<2) (ha.symm.dvd_of_dvd_mul_left hd)
  omega

lemma peak_index (ha : IsCoprime a n) : ∃ k : ℤ, Odd k ∧ IsCoprime k n ∧ a*k ≡ 1 [ZMOD n] := by
  obtain ⟨u,v,hu⟩ := ha
  have odd : ¬ 2 ∣ u ∨ ¬ 2 ∣ n := by
    by_contra! h
    have := Int.dvd_add (dvd_mul_of_dvd_left h.1 a) (dvd_mul_of_dvd_right h.2 v)
    rw [hu] at this
    omega
  obtain ⟨k,j,hk,hj⟩ : ∃ k j : ℤ, Odd k ∧ k*a+j*n=1 := by
    by_cases ho : 2 ∣ u
    · exact ⟨u+n,v-a,⟨(u+n)/2,by omega⟩,by linear_combination hu⟩
    exact ⟨u,v,⟨u/2,by omega⟩,hu⟩
  exact ⟨k,hk,⟨a,j,by rwa [mul_comm a]⟩,Int.modEq_iff_dvd.mpr ⟨j, by linear_combination -hj⟩⟩

end SpectralGeometry.Spin
