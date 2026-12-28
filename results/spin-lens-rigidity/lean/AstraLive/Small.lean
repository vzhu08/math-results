import AstraLive.SpinBase

namespace SpectralGeometry.Spin

variable {q n x y z w : ℤ}

private lemma odd_factor (h : ¬ q ∣ x) {m : ℤ} (hm : 2*x = q*m) : ∃ a : ℤ, m = 2*a+1 := by
  have hne : ¬ 2 ∣ m := by
    rintro ⟨a,ha⟩
    refine h ⟨a,?_⟩
    have hh : 2*x = 2*(q*a) := by rw [hm, ha]; ring
    omega
  exact ⟨m/2,by omega⟩

theorem small_channel {q x z : ℤ} (hq : 0 < q) (hd : divisor q x = divisor q z)
    (hx : q ∣ 2*x) : q ∣ x-z := by
  have hiff : q ∣ x ↔ q ∣ z := by
    unfold divisor at hd
    rw [← Int.gcd_eq_left_iff_dvd hq.le, ← Int.gcd_eq_left_iff_dvd hq.le, hd]
  by_cases he : q ∣ x
  · exact Int.dvd_sub he (hiff.mp he)
  have hdiv : q ∣ 2 * divisor q x := by
    rw [divisor, Int.gcd_eq_gcd_ab]
    obtain ⟨m,hm⟩ := hx
    exact ⟨2*q.gcdA x + m*q.gcdB x, by linear_combination q.gcdB x * hm⟩
  rw [hd] at hdiv
  have hz : q ∣ 2*z := by
    obtain ⟨a,ha⟩ := Int.gcd_dvd_right q z
    calc
      q ∣ 2 * divisor q z * a := Int.dvd_mul_of_dvd_left hdiv
      _ = 2*z := by rw [mul_assoc, divisor, ← ha]
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hz
  obtain ⟨a,ha⟩ := odd_factor he hm
  obtain ⟨b,hb⟩ := odd_factor (hiff.not.mp he) hn
  refine ⟨a-b,?_⟩
  have hh : 2*(x-z) = 2*(q*(a-b)) := by
    rw [ha] at hm
    rw [hb] at hn
    linear_combination hm - hn
  omega

theorem even_channel {q x : ℤ} (hq : 0 < q) (h : 4 ∣ reduced q x) : 2 ∣ q := by
  have hp : 0 < divisor q x := by
    unfold divisor
    have := Int.gcd_pos_of_ne_zero_left x hq.ne'
    omega
  obtain ⟨m,hm⟩ := h
  have he := (Int.ediv_eq_iff_eq_mul_left hp.ne' (Int.gcd_dvd_left q x)).mp hm
  exact ⟨2*m*divisor q x, by linear_combination he⟩

theorem exc_neg {q x : ℤ} : exceptional q (-x) ↔ exceptional q x := by
  simp only [exceptional, reduced, divisor, Int.gcd_neg]

private lemma neg_entry (q n x t : ℤ) : entry q n (-x) t = -entry q n x t := by
  have hp (u : ℤ) : parity q (-x) u = -parity q x u := by
    rw [parity, parity, show -x-u = -(x+u) by ring, show -x+u = -(x-u) by ring]
    simp only [Int.dvd_neg]
    ring
  simp only [entry, hp]
  split <;> ring

theorem channel_neg {q x y z w : ℤ} (h : channel q x y z w) :
    channel q (-x) (-y) (-z) (-w) := by
  have hdiv (v : ℤ) : divisor q (-v) = divisor q v := by simp only [divisor, Int.gcd_neg]
  refine ⟨by rw [hdiv,hdiv]; exact h.1, ?_⟩
  intro hne t
  have hh := h.2 (exc_neg.not.mp hne) t
  have hr : reduced q (-x) = reduced q x := by rw [reduced, reduced, hdiv]
  rw [hr, neg_entry, neg_entry, neg_entry, neg_entry, ← neg_add, ← neg_add, hh]

end SpectralGeometry.Spin
