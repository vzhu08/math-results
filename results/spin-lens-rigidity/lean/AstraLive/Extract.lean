import AstraLive.Rational
import AstraLive.Fibers

namespace SpectralGeometry.Spin

private lemma dbl_one {q p : ℤ} (hq : 0 < q) (hp : Odd p) :
    dbl q p 1 1 = 1 := by
  have he := dbl_eq hq hp (s := 1) (Or.inl rfl) 0
  rw [fiber_zero hq] at he
  simpa [pole,weight,angle] using he

theorem orders_equal {q r p u : ℤ} (hq : 0 < q) (hr : 0 < r)
    (hp : Odd p) (hu : Odd u)
    (h : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ z : ℝ, 0 < z → z < 1 →
      gen q p s z = gen r u s z) : q = r := by
  have he := (poles_equal hq hr h 1 (Or.inl rfl) 1).1
  rw [dbl_one hq hp, dbl_one hr hu, one_div, one_div, inv_inj, Int.cast_inj] at he
  exact he

theorem extract_data {q p r u v : ℤ} (hq : 0 < q) (hp : Odd p) (hr : Odd r)
    (hu : Odd u) (hv : Odd v) (hi : 2*q ∣ p*r-1) (hj : 2*q ∣ u*v-1)
    (h : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ z : ℝ, 0 < z → z < 1 →
      gen q p s z = gen q u s z) :
    (∀ e : ℤ, e = 1 ∨ e = -1 → ∀ k : ℤ,
      (if pole q (p*k) = pole q k then weight q p e k else 0) =
      (if pole q (u*k) = pole q k then weight q u e k else 0)) ∧
    (∀ e : ℤ, e = 1 ∨ e = -1 → ∀ k : ℤ,
      weight q p e k / (pole q k - pole q (p*k)) +
      weight q r e k / (pole q k - pole q (r*k)) =
      weight q u e k / (pole q k - pole q (u*k)) +
      weight q v e k / (pole q k - pole q (v*k))) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hf (k : ℤ) : ((fiber q k).card : ℝ) ≠ 0 := by
    exact_mod_cast (fiber_pos hq k).ne'
  constructor
  · intro e he k
    have ha := (poles_equal hq hq h e he (pole q k)).1
    rw [div_left_inj₀ hq', dbl_eq hq hp he, dbl_eq hq hu he, mul_right_inj' (hf k)] at ha
    exact ha
  intro e he k
  have ha := (poles_equal hq hq h e he (pole q k)).2
  rw [div_left_inj₀ hq', back_eq hq hp he hi, back_eq hq hu he hj,
    front_eq hq hp he, front_eq hq hr he, front_eq hq hu he, front_eq hq hv he,
    ← mul_add, ← mul_add, mul_right_inj' (hf k)] at ha
  exact ha

private lemma half_shift {p s : ℤ} (hp : Odd p) (hs : s = 1 ∨ s = -1) :
    2 * ((p-s)/2) = p-s := by
  obtain ⟨k,hk⟩ := hp
  omega

-- Value one detects exactly the multiples annihilating the half-shift.
private lemma double_one_iff {q p s : ℤ} (hq : 0 < q) (hp : Odd p)
    (hs : s = 1 ∨ s = -1) (k : ℤ) :
    (if pole q (p*k) = pole q k then weight q p s k else 0) = 1 ↔
      q ∣ ((p-s)/2)*k := by
  have hw : weight q p s k = 1 ↔ q ∣ ((p-s)/2)*k := by
    have hw' : weight q p s k = pole q (((p-s)/2)*k) := by
      rw [weight,pole,← mul_assoc,half_shift hp hs]
    have h0 : pole q 0 = 1 := by simp [pole,angle]
    rw [hw',← h0,pole_eq hq]
    simp
  constructor
  · split
    · exact hw.mp
    simp
  intro hd
  have he : q ∣ (p-s)*k := by
    rw [← half_shift hp hs, mul_assoc]
    exact dvd_mul_of_dvd_right hd 2
  have hpk : pole q (p*k) = pole q k := by
    rw [pole_eq hq]
    rcases hs with rfl|rfl
    · exact Or.inl (by simpa [sub_mul] using he)
    exact Or.inr (by simpa [sub_mul,add_mul] using he)
  rw [ite_eq_left hpk]
  exact hw.mpr hd

private lemma divisor_pos {q : ℤ} (hq : 0 < q) (x : ℤ) : 0 < divisor q x := by
  have := Int.gcd_pos_of_ne_zero_left x hq.ne'
  unfold divisor
  omega

-- Test the implication at k = q / gcd(q,x). Cancelling k transfers
-- the common divisor from x to y.
private lemma compare_divisors {q x y : ℤ} (hq : 0 < q)
    (h : ∀ k : ℤ, q ∣ x*k → q ∣ y*k) : divisor q x ≤ divisor q y := by
  apply Int.le_of_dvd (divisor_pos hq y)
  apply Int.dvd_coe_gcd (Int.gcd_dvd_left q x)
  obtain ⟨k,hk⟩ := (show divisor q x ∣ q from Int.gcd_dvd_left q x)
  have hk' : k ≠ 0 := by
    rintro rfl
    simp at hk
    exact hq.ne' hk
  have hx : q ∣ x*k := by
    obtain ⟨t,ht⟩ := (show divisor q x ∣ x from Int.gcd_dvd_right q x)
    refine ⟨t,?_⟩
    calc
      x*k = divisor q x * t * k := congrArg (· * k) ht
      _ = divisor q x * k * t := by ring
      _ = q*t := congrArg (· * t) hk.symm
  obtain ⟨u,hu⟩ := h k hx
  refine ⟨u, mul_right_cancel₀ hk' ?_⟩
  calc
    y*k = q*u := hu
    _ = (divisor q x * k)*u := congrArg (· * u) hk
    _ = divisor q x * u * k := by ring

theorem double_gcd {q p u s : ℤ} (hq : 0 < q) (hp : Odd p) (hu : Odd u)
    (hs : s = 1 ∨ s = -1)
    (hd : ∀ k : ℤ, (if pole q (p*k) = pole q k then weight q p s k else 0) =
      (if pole q (u*k) = pole q k then weight q u s k else 0)) :
    divisor q ((p-s)/2) = divisor q ((u-s)/2) := by
  have h (k : ℤ) : q ∣ ((p-s)/2)*k ↔ q ∣ ((u-s)/2)*k := by
    rw [← double_one_iff hq hp hs, ← double_one_iff hq hu hs, hd k]
  exact le_antisymm (compare_divisors hq fun k => (h k).mp)
    (compare_divisors hq fun k => (h k).mpr)

private lemma inv_divisor_le {q p r s : ℤ} (hq : 0 < q) (hp : Odd p) (hr : Odd r)
    (hi : 2*q ∣ p*r-1) (hs : s = 1 ∨ s = -1) :
    divisor q ((p-s)/2) ≤ divisor q ((r-s)/2) := by
  let x := (p-s)/2
  let y := (r-s)/2
  have he : q ∣ x*r + s*y := by
    obtain ⟨k,hk⟩ := hi
    refine ⟨k, mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) ?_⟩
    calc
      2 * (x*r + s*y) = (2*x)*r + s*(2*y) := by ring
      _ = (p-s)*r + s*(r-s) := by rw [show 2*x = p-s from half_shift hp hs,
        show 2*y = r-s from half_shift hr hs]
      _ = p*r-1 := by rcases hs with rfl|rfl <;> ring
      _ = 2*(q*k) := by rw [hk,mul_assoc]
  apply Int.le_of_dvd (divisor_pos hq y)
  have hd : divisor q x ∣ q := Int.gcd_dvd_left q x
  apply Int.dvd_coe_gcd hd
  have hx : divisor q x ∣ x*r := dvd_mul_of_dvd_left (Int.gcd_dvd_right q x) r
  have hy := Int.dvd_sub (Int.dvd_trans hd he) hx
  rw [add_sub_cancel_left] at hy
  change divisor q x ∣ y
  rcases hs with h|h <;> simpa only [h, one_mul, neg_mul, Int.dvd_neg] using hy

theorem inv_gcd {q p r s : ℤ} (hq : 0 < q) (hp : Odd p) (hr : Odd r)
    (hi : 2*q ∣ p*r-1) (hs : s = 1 ∨ s = -1) :
    divisor q ((p-s)/2) = divisor q ((r-s)/2) :=
  le_antisymm (inv_divisor_le hq hp hr hi hs)
    (inv_divisor_le hq hr hp (by rw [mul_comm r p]; exact hi) hs)

end SpectralGeometry.Spin
