import AstraLive.SpinBase

namespace SpectralGeometry.Spin

private lemma exceptional_cases {q a : ℤ} (hq : 0 < q) (he : exceptional q a) :
    0 < divisor q a ∧ (q = 15 * divisor q a ∨ q = 30 * divisor q a) := by
  refine ⟨?_, ?_⟩
  · unfold divisor
    have := Int.gcd_pos_of_ne_zero_left a hq.ne'
    omega
  have h : reduced q a * divisor q a = q := Int.ediv_mul_cancel (Int.gcd_dvd_left q a)
  rcases he with he|he
  · rw [he] at h
    exact Or.inl h.symm
  rw [he] at h
  exact Or.inr h.symm

theorem not_both_exceptional {q x y : ℤ} (hq : 0 < q) (hx : inversePair q x y)
    (h : exceptional q x) : ¬ exceptional q (x+1) := by
  intro h'
  have h₁ := exceptional_cases hq h
  have h₂ := exceptional_cases hq h'
  have hq3 : 3 ∣ q := by omega
  -- In the two factorizations of q the divisors agree up to a factor of two.
  have hd : 3 ∣ divisor q x ↔ 3 ∣ divisor q (x+1) := by omega
  have hx3 : 3 ∣ x ↔ 3 ∣ divisor q x :=
    ⟨Int.dvd_coe_gcd hq3, fun hd => Int.dvd_trans hd (Int.gcd_dvd_right q x)⟩
  have hx3' : 3 ∣ x+1 ↔ 3 ∣ divisor q (x+1) :=
    ⟨Int.dvd_coe_gcd hq3, fun hd => Int.dvd_trans hd (Int.gcd_dvd_right q (x+1))⟩
  have hp := hx3.trans (hd.trans hx3'.symm)
  have hn : ¬ 3 ∣ x := by
    intro h
    have := hp.mp h
    omega
  have hn' : ¬ 3 ∣ x+1 := fun h => hn (hp.mpr h)
  have hres : x % 3 = 1 := by
    rw [Int.dvd_iff_emod_eq_zero] at hn
    rw [Int.dvd_iff_emod_eq_zero, Int.add_emod] at hn'
    omega
  have hden : 3 ∣ 2*x+1 := by
    rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, Int.mul_emod, hres]
    decide
  have hmul : 3 ∣ (2*x+1)*y := Int.dvd_mul_of_dvd_left hden
  have hi : 3 ∣ x + (2*x+1)*y := by
    rw [show x + (2*x+1)*y = x + y + 2*x*y by ring]
    exact Int.dvd_trans hq3 hx
  omega

-- Fifteen is squarefree. The residue check only uses the fifteen possible
-- remainders, independently of the sign and size of z.
private lemma fifteen {z : ℤ} (hz : 15 ∣ z^2) : 15 ∣ z := by
  have h : ∀ i : Fin 15, (i.val : ℤ) * i.val % 15 = 0 → (i.val : ℤ) = 0 := by
    decide
  let i : Fin 15 := ⟨(z % 15).toNat, by omega⟩
  have hi : (i.val : ℤ) = z % 15 := by dsimp [i]; omega
  rw [Int.dvd_iff_emod_eq_zero, pow_two, Int.mul_emod, ← hi] at hz
  rw [Int.dvd_iff_emod_eq_zero, ← hi]
  exact h i hz

theorem exceptional_other {q a : ℤ} (hq : 0 < q) (he : exceptional q a)
    (hc : q ∣ 2 * (a+1)^2) : q ∣ 2 * (a+1) := by
  have hd : divisor q a ∣ 2 := by
    have h₁ : divisor q a ∣ 2 * (a+1)^2 := Int.dvd_trans (Int.gcd_dvd_left q a) hc
    have h₂ : divisor q a ∣ a * (2*a + 4) :=
      Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right q a)
    have h := Int.dvd_sub h₁ h₂
    rwa [show 2 * (a+1)^2 - a * (2*a + 4) = 2 by ring] at h
  have hsmall := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
  have hcases := exceptional_cases hq he
  have hq' : q = 15 ∨ q = 30 ∨ q = 60 := by omega
  rcases hq' with rfl|rfl|rfl
  · have h := fifteen (z := a+1) (by omega)
    omega
  · have h := fifteen (z := a+1) (by omega)
    omega
  have hdiv : divisor 60 a = 2 := by omega
  have ha : 2 ∣ a := hdiv ▸ (show divisor 60 a ∣ a from Int.gcd_dvd_right 60 a)
  obtain ⟨k,rfl⟩ := ha
  have hodd : 2 * (2*k+1)^2 = 4 * (2*k^2 + 2*k) + 2 := by ring
  omega

end SpectralGeometry.Spin
