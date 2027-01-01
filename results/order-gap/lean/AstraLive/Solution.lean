import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OrderGap.envelope {ι : Type*} (g r a b : ι → ℝ) (p : ι) (R L M D : ℝ)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R) (hL2 : L ≤ 2 * R ^ 2)
    (hM : 35 / 264 ≤ M) (hM' : M ≤ 1 / 4)
    (hr : ∀ i, r i ≤ R) (hrp : r p = R)
    (hab : ∀ i, 0 ≤ a i * b i ∧ a i * b i ≤ M) (hp : a p * b p = M)
    (he : ∀ i, (g i - r i * (a i * b i)) ^ 2 ≤
      L ^ 2 * ((1 / 4 - a i ^ 2) * (1 / 4 - b i ^ 2)))
    (hs : IsLUB (Set.range g) D) :
    R / 66 ≤ D ∧ D ≤ R / 4 ∧ |D - R * M| ≤ 31 / 132 * R ^ 2 := by
  have hbound (i : ι) :
      |g i - r i * (a i * b i)| ≤ L * (1 / 4 - a i * b i) := by
    have hcoef : (1 / 4 - a i ^ 2) * (1 / 4 - b i ^ 2) ≤ (1 / 4 - a i * b i) ^ 2 := by
      calc
        _ ≤ (1 / 4 - a i ^ 2) * (1 / 4 - b i ^ 2) + ((a i - b i) / 2) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        _ = _ := by ring
    have hsq : (g i - r i * (a i * b i)) ^ 2 ≤ (L * (1 / 4 - a i * b i)) ^ 2 := by
      rw [mul_pow]
      exact (he i).trans (mul_le_mul_of_nonneg_left hcoef (sq_nonneg L))
    have hpos := mul_nonneg hL (sub_nonneg.mpr ((hab i).2.trans hM'))
    exact le_of_le_of_eq (sq_le_sq.mp hsq) (abs_of_nonneg hpos)
  have hupper : D ≤ R * M + L * (1 / 4 - M) := by
    apply hs.2
    rintro _ ⟨i, rfl⟩
    calc
      g i ≤ L * (1 / 4 - a i * b i) + r i * (a i * b i) :=
        sub_le_iff_le_add.mp (abs_le.mp (hbound i)).2
      _ ≤ L * (1 / 4 - a i * b i) + R * (a i * b i) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hr i) (hab i).1)
      _ ≤ L * (1 / 4 - a i * b i) + R * (a i * b i) + (R - L) * (M - a i * b i) :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hLR) (sub_nonneg.mpr (hab i).2))
      _ = _ := by ring
  have hlower : R * M - L * (1 / 4 - M) ≤ D := by
    have h := (abs_le.mp (hbound p)).1
    rw [hrp, hp] at h
    have hD : g p ≤ D := hs.1 (Set.mem_range_self p)
    linarith only [h, hD]
  have hcoarse : L * (1 / 4 - M) ≤ R / 4 - R * M := by
    calc
      _ ≤ R * (1 / 4 - M) := mul_le_mul_of_nonneg_right hLR (sub_nonneg.mpr hM')
      _ = _ := by ring
  have hfine : L * (1 / 4 - M) ≤ 31 / 132 * R ^ 2 := by
    calc
      _ ≤ 2 * R ^ 2 * (1 / 4 - M) :=
        mul_le_mul_of_nonneg_right hL2 (sub_nonneg.mpr hM')
      _ ≤ 2 * R ^ 2 * (1 / 4 - 35 / 264) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hM _) (hL.trans hL2)
      _ = _ := by ring
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlower, hcoarse, mul_le_mul_of_nonneg_left hM hR]
  · linarith only [hupper, hcoarse]
  · linarith only [hlower, hfine]
  · linarith only [hupper, hfine]
