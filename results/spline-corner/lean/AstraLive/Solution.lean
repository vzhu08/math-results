import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem SplineCorner.pairing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r f g u v : H) (A B E : ℝ) (hB : 0 < B) (hAB : A ≤ B)
    (hr : ‖r‖ ^ 2 = A ^ 2)
    (hf : ‖f‖ ^ 2 = A * B) (hg : ‖g‖ ^ 2 = A * B)
    (hrf : inner ℝ r f = A ^ 2) (hrg : inner ℝ r g = A ^ 2)
    (hfu : inner ℝ f u = 0) (hgv : inner ℝ g v = 0)
    (hE : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ E) :
    B * (inner ℝ r (u + v)) ^ 2 ≤ 2 * A ^ 2 * (B - A) * E := by
  have component (t w : H) (ht : ‖t‖ ^ 2 = A * B)
      (hrt : inner ℝ r t = A ^ 2) (htw : inner ℝ t w = 0) :
      B * (inner ℝ r w) ^ 2 ≤ A ^ 2 * (B - A) * ‖w‖ ^ 2 := by
    have hres : ‖B • r - A • t‖ ^ 2 = B * (A ^ 2 * (B - A)) := by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hrt]
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr, ht]
      ring
    have hproj : inner ℝ (B • r - A • t) w = B * inner ℝ r w := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, htw, mul_zero, sub_zero]
    have hcs : ‖inner ℝ (B • r - A • t) w‖ ≤ ‖B • r - A • t‖ * ‖w‖ :=
      norm_inner_le_norm _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, hres, hproj] at hsq
    apply le_of_mul_le_mul_left _ hB
    calc
      B * (B * (inner ℝ r w) ^ 2) = (B * inner ℝ r w) ^ 2 := by ring
      _ ≤ B * (A ^ 2 * (B - A)) * ‖w‖ ^ 2 := hsq
      _ = B * (A ^ 2 * (B - A) * ‖w‖ ^ 2) := by ring
  have hu := component f u hf hrf hfu
  have hv := component g v hg hrg hgv
  have hsum (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith only [sq_nonneg (x - y)]
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  rw [inner_add_right]
  calc
    B * (inner ℝ r u + inner ℝ r v) ^ 2 ≤
        B * (2 * ((inner ℝ r u) ^ 2 + (inner ℝ r v) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hsum _ _) hB.le
    _ = 2 * (B * (inner ℝ r u) ^ 2 + B * (inner ℝ r v) ^ 2) := by ring
    _ ≤ 2 * (A ^ 2 * (B - A) * ‖u‖ ^ 2 + A ^ 2 * (B - A) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hu hv) htwo
    _ = 2 * A ^ 2 * (B - A) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
    _ ≤ 2 * A ^ 2 * (B - A) * E :=
      mul_le_mul_of_nonneg_left hE
        (mul_nonneg (mul_nonneg htwo (sq_nonneg A)) (sub_nonneg.mpr hAB))

theorem SplineCorner.twoCells
    (p s A B : ℝ) (hp : 1 ≤ p) (hs : 0 ≤ s) (hsp : s + 1 ≤ p)
    (ha : A = (p + 1) ^ 2 - (s + 1) ^ 2 / 2)
    (hb : B = A + 2 * p + 3) :
    p * (2 * A ^ 2 * (B - A)) ≤ 8 * B * (A ^ 2 - 1 / 4) := by
  have hsp2 := pow_le_pow_left₀ (show 0 ≤ s + 1 by linarith only [hs]) hsp 2
  have hA : 1 ≤ A := by
    nlinarith only [ha, hsp2, hp, sq_nonneg p]
  have hgap : 0 ≤ 2 * A - p ^ 2 := by
    nlinarith only [ha, hsp2, hp]
  have hsq : A ≤ A ^ 2 := by
    nlinarith only [hA, sq_nonneg (A - 1)]
  have h₁ := mul_nonneg hgap (sq_nonneg A)
  have h₂ := mul_nonneg (show 0 ≤ p by linarith only [hp])
    (sub_nonneg.mpr (hA.trans hsq))
  rw [hb]
  apply sub_nonneg.mp
  calc
    0 ≤ 4 * ((2 * A - p ^ 2) * A ^ 2) + 10 * (p * (A ^ 2 - 1)) +
        24 * A ^ 2 - 2 * A + 6 * p - 6 := by
      linarith only [h₁, h₂, hsq, hA, hp]
    _ = _ := by ring

theorem SplineCorner.coefficientLift
    {I J : Type*} [Fintype I] [Fintype J]
    (T : I → J → ℝ) (h : I → ℝ) (D : ℝ) (w : J → ℝ)
    (hD : 0 < D) (hw : ∀ j, 0 < w j)
    (ht : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j, T i j = 1)
    (hcol : ∀ j, D * (∑ i, T i j) ≤ w j) :
    D * (∑ j, (∑ i, T i j * h i) ^ 2 / w j) ≤ ∑ i, h i ^ 2 := by
  have column (j : J) :
      D * ((∑ i, T i j * h i) ^ 2 / w j) ≤ ∑ i, T i j * h i ^ 2 := by
    generalize hb : (∑ i, T i j * h i) = b
    have hs :
        (∑ i, (2 * w j * D * b) * (T i j * h i)) ≤
          ∑ i, ((w j) ^ 2 * (T i j * h i ^ 2) + (D * b) ^ 2 * T i j) := by
      apply Finset.sum_le_sum
      intro i _
      apply sub_nonneg.mp
      calc
        0 ≤ T i j * (w j * h i - D * b) ^ 2 :=
          mul_nonneg (ht i j) (sq_nonneg _)
        _ = _ := by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hb] at hs
    have hc := mul_le_mul_of_nonneg_left (hcol j) (mul_nonneg hD.le (sq_nonneg b))
    rw [← mul_div_assoc, div_le_iff₀ (hw j)]
    apply le_of_mul_le_mul_left _ (hw j)
    linarith only [hs, hc]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j, ∑ i, T i j * h i ^ 2 := Finset.sum_le_sum (fun j _ => column j)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, hrow i, one_mul]
