import AstraLive.SpinBase

namespace SpectralGeometry.Spin

private lemma odd_multiple {q x y : ℤ} (hx : inversePair q x y) (h : shift q x y) :
    ∃ k : ℤ, 4 * x * (x + 1) = q * (2 * k + 1) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := h
  refine ⟨u - x - 1 - (2*x+1)*v, ?_⟩
  linear_combination 2 * hu - (2*x+1) * hv

private lemma reduced_four {q x k : ℤ} (hq : 0 < q)
    (hd : divisor q x * 4 ∣ q * (2*k + 1)) : 4 ∣ reduced q x := by
  have hp : divisor q x ≠ 0 := by
    unfold divisor
    exact Int.ofNat_ne_zero.mpr (Int.gcd_pos_of_ne_zero_left x hq.ne').ne'
  have he : divisor q x * reduced q x = q :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left q x)
  have hm : 4 ∣ reduced q x * (2*k + 1) := by
    apply Int.dvd_of_mul_dvd_mul_left hp
    rw [← mul_assoc, he]
    exact hd
  obtain ⟨n,hn⟩ := hm
  refine ⟨(1 - 2*k)*n + reduced q x * k^2, ?_⟩
  linear_combination (1 - 2*k) * hn

theorem shift_orders {q x y : ℤ} (hq : 0 < q) (hx : inversePair q x y) (h : shift q x y) :
    4 ∣ reduced q x ∧ 4 ∣ reduced q (x+1) := by
  obtain ⟨k,hk⟩ := odd_multiple hx h
  constructor
  · apply reduced_four (k := k) hq
    rw [← hk, mul_comm (divisor q x) 4]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left 4 (Int.gcd_dvd_right q x)) _
  · apply reduced_four (k := k) hq
    rw [← hk, mul_comm (divisor q (x+1)) 4, mul_assoc]
    exact mul_dvd_mul_left 4 (dvd_mul_of_dvd_right (Int.gcd_dvd_right q (x+1)) _)

private lemma shared {q x z : ℤ} (h : divisor q x = divisor q z) :
    ∃ a : ℤ, x - z = (q * q.gcdA x + x * q.gcdB x) * a := by
  rw [← Int.gcd_eq_gcd_ab]
  have hx : divisor q x ∣ x := Int.gcd_dvd_right q x
  have hz : divisor q x ∣ z := by rw [h]; exact Int.gcd_dvd_right q z
  exact Int.dvd_sub hx hz

private lemma even_gap {q x z : ℤ} (h : divisor q x = divisor q z)
    (hq : 2 ∣ q) (hx : 2 ∣ x) : 2 ∣ x-z := by
  obtain ⟨a,ha⟩ := shared h
  obtain ⟨b,hb⟩ := hq
  obtain ⟨c,hc⟩ := hx
  refine ⟨(b * q.gcdA x + c * q.gcdB x) * a, ?_⟩
  linear_combination ha + q.gcdA x * a * hb + q.gcdB x * a * hc

private lemma four_gap {q x z k : ℤ} (hx : 4 * x * (x + 1) = q * (2*k + 1))
    (h₀ : divisor q x = divisor q z) (h₁ : divisor q (x+1) = divisor q (z+1)) :
    q ∣ 4 * (x-z) := by
  obtain ⟨a,ha⟩ := shared h₀
  obtain ⟨b,hb⟩ := shared h₁
  refine ⟨4 * (x+1) * q.gcdA x * a - 4*x * q.gcdA (x+1) * b +
    (2*k+1) * (q.gcdB x * a - q.gcdB (x+1) * b), ?_⟩
  linear_combination 4 * (x+1) * ha - 4*x * hb +
    (q.gcdB x * a - q.gcdB (x+1) * b) * hx

theorem shifted {q x y z w : ℤ} (hq : 0 < q) (hx : inversePair q x y)
    (hz : inversePair q z w) (h : shift q x y) (h' : shift q z w)
    (h₀ : divisor q x = divisor q z) (h₁ : divisor q (x+1) = divisor q (z+1)) :
    q ∣ x-z ∨ q ∣ y-z := by
  obtain ⟨k,hk⟩ := odd_multiple hx h
  obtain ⟨j,hj⟩ := odd_multiple hz h'
  obtain ⟨m,hm⟩ := four_gap hk h₀ h₁
  obtain ⟨v,hv⟩ := h
  have hq₂ : 2 ∣ q := ⟨y-x-q*v, by linear_combination -hv⟩
  have he : 2 ∣ x-z := by
    rcases (show 2 ∣ x ∨ 2 ∣ x+1 by omega) with h | h
    · exact even_gap h₀ hq₂ h
    · have := even_gap h₁ hq₂ h
      omega
  obtain ⟨p,hp⟩ := (show 2 ∣ x+z by omega)
  have hmul : m * (x+z+1) = 2*(k-j) := by
    apply mul_left_cancel₀ hq.ne'
    linear_combination hk - hj - (x+z+1)*hm
  have hm₂ : m = 2 * (k-j-m*p) := by
    linear_combination hmul - m*hp
  obtain ⟨e,he⟩ := (show q ∣ 2 * (x-z) by
    refine ⟨k-j-m*p, ?_⟩
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
    linear_combination hm + q*hm₂)
  rcases (show 2 ∣ e ∨ 2 ∣ e+1 by omega) with ⟨u,hu⟩ | ⟨u,hu⟩
  · left
    refine ⟨u, ?_⟩
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
    linear_combination he + q*hu
  · right
    refine ⟨v+u, ?_⟩
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
    linear_combination he + hv + q*hu

end SpectralGeometry.Spin
