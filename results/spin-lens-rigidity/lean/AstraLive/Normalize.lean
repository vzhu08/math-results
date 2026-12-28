import AstraLive.LensBase
import AstraLive.Small
import Mathlib.Tactic.FieldSimp

namespace SpectralGeometry.Spin

namespace Normalization

variable {q x y z n d : ℤ}

lemma quotient (hd : 0 < d) (hn : d*n = q) (hz : divisor q z = d) :
    d * (z / d) = z ∧ IsCoprime (z / d) n := by
  have hz' : d * (z/d) = z := Int.mul_ediv_cancel' (by rw [← hz]; exact Int.gcd_dvd_right q z)
  refine ⟨hz',q.gcdB z,q.gcdA z,?_⟩
  apply mul_left_cancel₀ hd.ne'
  rw [divisor, Int.gcd_eq_gcd_ab] at hz
  linear_combination hz + q.gcdB z * hz' + q.gcdA z * hn

lemma odd_of_even (he : 2 ∣ n) (hc : IsCoprime x n) : ¬ 2 ∣ x := by
  obtain ⟨a,b,h⟩ := hc
  rintro ⟨k,hk⟩
  obtain ⟨m,hm⟩ := he
  have hh : (2:ℤ) ∣ 1 :=
    ⟨a*k+b*m, by linear_combination -h + a*hk + b*hm⟩
  omega

lemma rescale {v : ℤ} (hq : 0 < q) (hn : 1 < n) (he : 2*z*n = q*v) (k : ℤ) :
    sn q z k = Real.sin (angle n (v*k)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h : 2 * (z : ℝ) * n = q * (v : ℝ) := by exact_mod_cast he
  unfold sn angle
  congr 1
  push_cast
  rw [div_eq_div_iff hq' hn']
  linear_combination Real.pi * (k : ℝ) * h

lemma same_div {a b : ℤ} (h : q ∣ a-b) : q ∣ a ↔ q ∣ b := by
  obtain ⟨k,hk⟩ := h
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m-k, by linear_combination hm - hk⟩
  · rintro ⟨m,hm⟩
    exact ⟨m+k, by linear_combination hm + hk⟩

lemma opp_div {a b : ℤ} (h : q ∣ a+b) : q ∣ a ↔ q ∣ b := by
  obtain ⟨k,hk⟩ := h
  constructor <;> rintro ⟨m,hm⟩ <;> exact ⟨k-m, by linear_combination hk - hm⟩

lemma half_shift (h : 2 ∣ q) : shift q x y ↔ q ∣ y-x-q/2 := by
  have hh := Int.mul_ediv_cancel' h
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have he : 2*(y-x-q/2) = 2*(q*m) := by linear_combination hm - hh
    omega
  · rintro ⟨m,hm⟩
    exact ⟨m, by linear_combination 2 * hm + hh⟩

lemma cancel_entry (heven : 4 ∣ n → 2 ∣ q)
    (hc : q ∣ x+y ∨ (4 ∣ n ∧ shift q x y)) (t : ℤ) :
    entry q n x t + entry q n y t = 0 := by
  rcases hc with ho|⟨hn,hs⟩
  · have hp (u : ℤ) : parity q y u = -parity q x u := by
      have h₁ : q ∣ y-u ↔ q ∣ x+u := opp_div (by rw [show y-u+(x+u) = x+y by ring]; exact ho)
      have h₂ : q ∣ y+u ↔ q ∣ x-u := opp_div (by rw [show y+u+(x-u) = x+y by ring]; exact ho)
      simp only [parity, h₁, h₂]
      ring
    simp only [entry, hp]
    split <;> ring
  · have hh := Int.mul_ediv_cancel' (heven hn)
    obtain ⟨m,hm⟩ := (half_shift (heven hn)).mp hs
    have h₁ : q ∣ y-t ↔ q ∣ x-(t+q/2) :=
      same_div ⟨m+1, by linear_combination hm + hh⟩
    have h₂ : q ∣ y+t ↔ q ∣ x+(t+q/2) :=
      same_div ⟨m, by linear_combination hm⟩
    have h₃ : q ∣ y-(t+q/2) ↔ q ∣ x-t :=
      same_div ⟨m, by linear_combination hm⟩
    have h₄ : q ∣ y+(t+q/2) ↔ q ∣ x+t :=
      same_div ⟨m+1, by linear_combination hm + hh⟩
    simp only [entry, parity, hn, ↓reduceIte, h₁, h₂, h₃, h₄]
    ring

lemma four_when_shifted (hq : 0 < q) (hd : divisor q x = divisor q y) (hs : shift q x y) :
    4 ∣ reduced q x := by
  let d := divisor q x
  let N := reduced q x
  have hp : 0 < d := by
    have := Int.gcd_pos_of_ne_zero_left x hq.ne'
    unfold d divisor
    omega
  have hN : d * N = q := Int.mul_ediv_cancel' (Int.gcd_dvd_left q x)
  obtain ⟨hx,cx⟩ := quotient hp hN (show divisor q x = d from rfl)
  obtain ⟨hy,cy⟩ := quotient hp hN hd.symm
  obtain ⟨j,hj⟩ := hs
  have hdif : 2*(y/d-x/d) = N*(2*j+1) := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination hj + 2*hy - 2*hx - (2*j+1)*hN
  have he : 2 ∣ N := ⟨y/d-x/d-N*j, by linear_combination -hdif⟩
  have hxo := odd_of_even he cx
  have hyo := odd_of_even he cy
  obtain ⟨b,hb⟩ := (show 2 ∣ y/d-x/d by omega)
  obtain ⟨a,ha⟩ := he
  change 4 ∣ N
  exact ⟨b-a*j, by linear_combination -hdif + 2*hb - 2*j*ha⟩

lemma cancel_angle (hq : 0 < q) (h : sn q x 1 = -sn q y 1) :
    q ∣ x+y ∨ shift q x y := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have he := eq_neg_iff_add_eq_zero.mp h
  unfold sn angle at he
  rw [Real.sin_add_sin] at he
  push_cast at he
  rcases mul_eq_zero.mp he with hs | hc
  · obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp
      ((mul_eq_zero.mp hs).resolve_left (by norm_num))
    field_simp at hm
    left
    refine ⟨m,?_⟩
    exact_mod_cast (show (x : ℝ) + y = q * (m : ℝ) by
      linear_combination -hm)
  · rw [← Real.sin_add_pi_div_two] at hc
    obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hc
    field_simp at hm
    right
    refine ⟨-m,?_⟩
    exact_mod_cast (show 2*((y : ℝ)-x) - q = 2*(q : ℝ)*(-(m : ℝ)) by
      linear_combination hm)

end Normalization
open Normalization

theorem normalize_pair {q x : ℤ} (hq : 0 < q) (hx : ¬ q ∣ 2*x) (he : ¬ exceptional q x) :
    ∃ (n : ℤ) (v : ℤ → ℤ), 1 < n ∧ n ≠ 15 ∧ ∀ z : ℤ, divisor q z = divisor q x →
      IsCoprime (v z) n ∧ v z ≡ v x [ZMOD 2] ∧
      ∀ k : ℤ, sn q z k = Real.sin (angle n (v z*k)) := by
  let d := divisor q x
  let N := reduced q x
  have hd : 0 < d := by
    have := Int.gcd_pos_of_ne_zero_left x hq.ne'
    unfold d divisor
    omega
  have hN : d * N = q := Int.mul_ediv_cancel' (Int.gcd_dvd_left q x)
  have hpos : 0 < N := Int.ediv_pos_of_pos_of_dvd hq hd.le (Int.gcd_dvd_left q x)
  obtain ⟨hx',hcx⟩ := quotient hd hN (show divisor q x = d from rfl)
  have hbig : 2 < N := by
    by_contra h
    apply hx
    rcases (show N = 1 ∨ N = 2 by omega) with h | h
    · rw [h, mul_one] at hN
      exact ⟨2*(x/d), by linear_combination -2*hx' + 2*(x/d)*hN⟩
    · rw [h] at hN
      exact ⟨x/d, by linear_combination -2*hx' + (x/d)*hN⟩
  change ¬ (N = 15 ∨ N = 30) at he
  by_cases hev : 2 ∣ N
  · obtain ⟨n,hn⟩ := hev
    have hn' : 1 < n := by omega
    refine ⟨n, fun z => z/d, hn', by omega, ?_⟩
    intro z hz
    obtain ⟨hz',hcz⟩ := quotient hd hN hz
    have ho := odd_of_even (show 2 ∣ N from ⟨n,hn⟩) hcz
    have ho' := odd_of_even (show 2 ∣ N from ⟨n,hn⟩) hcx
    rw [hn] at hcz hN
    refine ⟨hcz.of_mul_right_right, Int.modEq_iff_dvd.mpr (by change 2 ∣ x/d - z/d; omega), ?_⟩
    exact rescale hq hn' (by linear_combination -2*n*hz' + (z/d)*hN)
  · refine ⟨N, fun z => 2*(z/d), by omega, by omega, ?_⟩
    intro z hz
    obtain ⟨hz',hcz⟩ := quotient hd hN hz
    have ht : IsCoprime 2 N := ⟨-(N/2), 1, by omega⟩
    refine ⟨ht.mul_left hcz, Int.modEq_iff_dvd.mpr (by change 2 ∣ 2*(x/d) - 2*(z/d); omega), ?_⟩
    exact rescale hq (by omega) (by linear_combination -2*N*hz' + 2*(z/d)*hN)

theorem cancel_sine {q x y : ℤ} (hq : 0 < q) (hd : divisor q x = divisor q y)
    (h : sn q x 1 = -sn q y 1) (t : ℤ) :
    entry q (reduced q x) x t + entry q (reduced q x) y t = 0 := by
  apply cancel_entry (even_channel hq)
  rcases cancel_angle hq h with ho | hs
  · exact Or.inl ho
  · exact Or.inr ⟨four_when_shifted hq hd hs, hs⟩

end SpectralGeometry.Spin
