import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace BinaryGrowth

set_option maxHeartbeats 1200000 in
theorem norm_bound (B D H X U n K : ℕ) (hB : 0 < B) (hD : 0 < D)
    (hH : 0 < H) (hX : 0 < X) (hU : 0 < U)
    (hnorm : X ^ 2 + D * U ^ 2 = H * B ^ n) (hsmall : U ^ 3 ≤ B ^ n)
    (abc : ∀ a b L m : ℕ, 0 < a → 0 < b → 0 < L → a.Coprime b →
      a * b * (a + b) ∣ L ^ m → (a + b) ^ 6 ≤ K * L ^ 7) :
    B ^ n ≤ K ^ 6 * D ^ 78 * B ^ 42 * H ^ 27 := by
  obtain ⟨e, x, u, he, hxu, hxe, hue⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left U hX)
  have hx : 0 < x := Nat.pos_of_mul_pos_right (by rw [← hxe]; exact hX)
  have hu : 0 < u := Nat.pos_of_mul_pos_right (by rw [← hue]; exact hU)
  let g := Nat.gcd (x ^ 2) (D * u ^ 2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hgd : g ∣ D :=
    ((hxu.pow 2 2).coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_right _ _)
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime (x ^ 2) (D * u ^ 2)
  change x ^ 2 = a * g at ha
  change D * u ^ 2 = b * g at hb
  have hap : 0 < a := Nat.pos_of_mul_pos_right (by rw [← ha]; positivity)
  have hbp : 0 < b := Nat.pos_of_mul_pos_right (by rw [← hb]; positivity)
  have hc : H * B ^ n = (a + b) * g * e ^ 2 := by
    calc
      _ = (x ^ 2 + D * u ^ 2) * e ^ 2 := by rw [← hnorm, hxe, hue]; ring
      _ = _ := by rw [ha, hb]; ring
  have hdvd : a * b * (a + b) ∣ (x * u * D * B * H) ^ (n + 2) := by
    have hd1 : a ∣ x ^ 2 := ⟨g, ha⟩
    have hd2 : b ∣ D * u ^ 2 := ⟨g, hb⟩
    have hd3 : a + b ∣ H * B ^ n := ⟨g * e ^ 2, by rw [hc]; ring⟩
    apply dvd_trans (mul_dvd_mul (mul_dvd_mul hd1 hd2) hd3)
    rw [show x ^ 2 * (D * u ^ 2) * (H * B ^ n) =
      x ^ 2 * u ^ 2 * D * B ^ n * H by ring, mul_pow, mul_pow, mul_pow, mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
      (dvd_pow_self _ (by omega))) (pow_dvd_pow _ (by omega))) (dvd_pow_self _ (by omega))
  have hraw := abc a b (x * u * D * B * H) (n + 2) hap hbp (by positivity) hab hdvd
  have hcombined : (H * B ^ n) ^ 6 ≤ K * (X * U * D * B * H) ^ 7 * D ^ 6 := by
    calc
      _ = (a + b) ^ 6 * g ^ 6 * e ^ 12 := by rw [hc]; ring
      _ ≤ K * (x * u * D * B * H) ^ 7 * D ^ 6 * e ^ 14 := by
        have : g ≤ D := Nat.le_of_dvd hD hgd
        gcongr
        decide
      _ = _ := by rw [hxe, hue]; ring
  have hxl : X ^ 2 ≤ H * B ^ n := by rw [← hnorm]; omega
  let c := (H * B ^ n) ^ 21 * (B ^ n) ^ 14 * H ^ 15
  apply Nat.le_of_mul_le_mul_left (c := c) _ (by unfold c; positivity)
  calc
    _ = ((H * B ^ n) ^ 6) ^ 6 := by unfold c; ring
    _ ≤ (K * (X * U * D * B * H) ^ 7 * D ^ 6) ^ 6 := by gcongr
    _ = K ^ 6 * (X ^ 2) ^ 21 * (U ^ 3) ^ 14 * D ^ 78 * B ^ 42 * H ^ 42 := by ring
    _ ≤ K ^ 6 * (H * B ^ n) ^ 21 * (B ^ n) ^ 14 * D ^ 78 * B ^ 42 * H ^ 42 := by gcongr
    _ = _ := by unfold c; ring

end BinaryGrowth
