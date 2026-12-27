import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CatalystHeight

/-- Isolate one complementary product by eliminating the common corner. -/
private lemma switch_bound {p q r s u v x H : ℝ}
    (hp : 1 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hd : |p*s-q*r| = 1)
    (hu : |u| ≤ H) (hv : |v| ≤ H) (he : x * (p*s-q*r) = q*u-p*v) :
    x ≤ H * (p+q) := by
  have hp' : 0 ≤ p := le_trans zero_le_one hp
  calc
    x = |x * (p*s-q*r)| := by rw [abs_mul, hd, mul_one, abs_of_nonneg hx]
    _ = |q*u-p*v| := by rw [he]
    _ ≤ |q*u| + |p*v| := abs_sub _ _
    _ = q * |u| + p * |v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp', abs_of_nonneg hq]
    _ ≤ q * H + p * H := add_le_add (mul_le_mul_of_nonneg_left hu hq)
      (mul_le_mul_of_nonneg_left hv hp')
    _ = H * (p+q) := by ring

private lemma loose {p q x H : ℝ}
    (hp : 1 ≤ p) (hq : q ≤ p) (hH : 0 ≤ H) (hx : x ≤ H * (p+q)) :
    x ≤ 2 * H * p^2 := by
  have h : p+q ≤ 2*p^2 := by nlinarith only [hp, hq, sq_nonneg (p-1)]
  calc
    _ ≤ H * (2*p^2) := hx.trans (mul_le_mul_of_nonneg_left h hH)
    _ = _ := by ring

private def Dense (p q r s : ℝ) : Prop := p = 1 ∧ q = 1 ∧ s = r + 1

private lemma two_of_three {P Q R U V W : Prop} (a : P ∨ U) (b : Q ∨ V) (c : R ∨ W) :
    ((P ∧ Q) ∨ (U ∧ V)) ∨ ((P ∧ R) ∨ (U ∧ W)) ∨ ((Q ∧ R) ∨ (V ∧ W)) := by
  rcases a with a | a <;> rcases b with b | b
  · exact .inl (.inl ⟨a,b⟩)
  · rcases c with c | c
    · exact .inr (.inl (.inl ⟨a,c⟩))
    · exact .inr (.inr (.inr ⟨b,c⟩))
  · rcases c with c | c
    · exact .inr (.inr (.inl ⟨b,c⟩))
    · exact .inr (.inl (.inr ⟨a,c⟩))
  · exact .inl (.inr ⟨a,b⟩)

/-- Two ordinary sites give separate bounds. Two dense sites share the
bound from a double switch and the arithmetic-geometric mean inequality. -/
private lemma pair_bound {p q r s a b c d x y H : ℝ}
    (hH : 0 ≤ H) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ H * (p+q)) (hy' : y ≤ H * (a+b))
    (shape : (p+q ≤ p^2 ∧ a+b ≤ a^2) ∨ (Dense p q r s ∧ Dense a b c d))
    (jump : Dense p q r s → Dense a b c d → x+y ≤ 2*H) :
    x*y ≤ H^2*(p*a)^2 := by
  rcases shape with ⟨hp,ha⟩ | ⟨hp,ha⟩
  · have hu := hx'.trans (mul_le_mul_of_nonneg_left hp hH)
    have hv := hy'.trans (mul_le_mul_of_nonneg_left ha hH)
    calc
      _ ≤ H*p^2*(H*a^2) := mul_le_mul hu hv hy (hx.trans hu)
      _ = _ := by ring
  · have h := mul_self_le_mul_self (add_nonneg hx hy) (jump hp ha)
    rw [hp.1, ha.1]
    nlinarith only [h, sq_nonneg (x-y)]

end CatalystHeight

theorem CatalystHeight.lower_aux
    (A B H : ℝ) (hA : 0 < A) (hH : 0 ≤ H) (hB : H < B)
    (p q r s : Fin 3 → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ p i)
    (hr : ∀ i, 0 < r i)
    (hdet : ∀ i, |p i * s i - q i * r i| = 1)
    (hshape : ∀ i, p i + q i ≤ (p i)^2 ∨
      (p i = 1 ∧ q i = 1 ∧ s i = r i + 1))
    (hcorner : ∀ a b c : Bool,
      |B * (if a then q 0 else p 0) * (if b then q 1 else p 1) * (if c then q 2 else p 2)
       - A * (if a then s 0 else r 0) * (if b then s 1 else r 1) * (if c then s 2 else r 2)| ≤ H) :
    A * (B - H)^2 ≤ 2 * H^3 := by
  have h0 := hcorner false false false
  have h1 := hcorner true false false
  have h2 := hcorner false true false
  have h3 := hcorner false false true
  have h12 := hcorner true true false
  have h13 := hcorner true false true
  have h23 := hcorner false true true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1 h2 h3 h12 h13 h23
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have hx : 0 ≤ A*r 1*r 2 := by positivity
  have hy : 0 ≤ A*r 0*r 2 := by positivity
  have hz : 0 ≤ A*r 0*r 1 := by positivity
  have sx := CatalystHeight.switch_bound (hp 0) (hq 0).1 hx (hdet 0) h0 h1 (by ring)
  have sy := CatalystHeight.switch_bound (hp 1) (hq 1).1 hy (hdet 1) h0 h2 (by ring)
  have sz := CatalystHeight.switch_bound (hp 2) (hq 2).1 hz (hdet 2) h0 h3 (by ring)
  have hu : 1 ≤ p 0 * p 1 * p 2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hp 0) (hp 1)) (hp 2)
  have hu' : 0 < p 0 * p 1 * p 2 := lt_of_lt_of_le zero_lt_one hu
  have hlo : (B-H)*(p 0*p 1*p 2) ≤ A*r 0*r 1*r 2 := by
    linarith only [(abs_le.mp h0).2, mul_le_mul_of_nonneg_left hu hH]
  have hsq := mul_self_le_mul_self (mul_nonneg (sub_nonneg.mpr hB.le) hu'.le) hlo
  apply le_of_mul_le_mul_right _ (pow_pos hu' 2)
  calc
    _ = A * (((B-H)*(p 0*p 1*p 2))*((B-H)*(p 0*p 1*p 2))) := by ring
    _ ≤ A * ((A*r 0*r 1*r 2)*(A*r 0*r 1*r 2)) := mul_le_mul_of_nonneg_left hsq hA.le
    _ = (A*r 1*r 2)*(A*r 0*r 2)*(A*r 0*r 1) := by ring
    _ ≤ _ := by
      rcases CatalystHeight.two_of_three (hshape 0) (hshape 1) (hshape 2) with h | h | h
      · have hxy := CatalystHeight.pair_bound hH hx hy sx sy h (by
          intro a b
          rw [a.1, b.1] at h0
          rw [a.2.1, a.2.2, b.2.1, b.2.2] at h12
          linarith only [(abs_le.mp h0).2, (abs_le.mp h12).1, mul_pos hA r2])
        have lz := CatalystHeight.loose (hp 2) (hq 2).2 hH sz
        linarith only [mul_le_mul hxy lz hz (by positivity)]
      · have hxz := CatalystHeight.pair_bound hH hx hz sx sz h (by
          intro a b
          rw [a.1, b.1] at h0
          rw [a.2.1, a.2.2, b.2.1, b.2.2] at h13
          linarith only [(abs_le.mp h0).2, (abs_le.mp h13).1, mul_pos hA r1])
        have ly := CatalystHeight.loose (hp 1) (hq 1).2 hH sy
        linarith only [mul_le_mul hxz ly hy (by positivity)]
      · have hyz := CatalystHeight.pair_bound hH hy hz sy sz h (by
          intro a b
          rw [a.1, b.1] at h0
          rw [a.2.1, a.2.2, b.2.1, b.2.2] at h23
          linarith only [(abs_le.mp h0).2, (abs_le.mp h23).1, mul_pos hA r0])
        have lx := CatalystHeight.loose (hp 0) (hq 0).2 hH sx
        linarith only [mul_le_mul hyz lx hx (by positivity)]
