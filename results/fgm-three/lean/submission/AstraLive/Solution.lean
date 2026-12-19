import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

namespace Convex19

/-- The weighted minimum and its equality case, assuming the interpolation
bound, the row-sum decomposition and the kernel property of the slack.
Here M and Q denote the corresponding quadratic forms evaluated on g. -/
theorem weighted_minimum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g₀ g₁ g₂ g₃ s : E) (c r₀ r₁ r₂ r₃ M Q : ℝ)
    (hc : 0 < c)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hr : r₀ + r₁ + r₂ + r₃ = 10000 * c)
    (hs : s = (9 : ℝ) • g₀ + (23 : ℝ) • g₁ +
      (49 : ℝ) • g₂ + (19 : ℝ) • g₃)
    (hinterp : M ≤ ⟪x, s⟫)
    (hrow : 200 * M - c * ‖s‖ ^ 2 =
      r₀ * ‖g₀‖ ^ 2 + r₁ * ‖g₁‖ ^ 2 +
      r₂ * ‖g₂‖ ^ 2 + r₃ * ‖g₃‖ ^ 2 + Q)
    (hQ : 0 ≤ Q)
    (hker : Q = 0 → g₁ = g₀ ∧ g₂ = g₀ ∧ g₃ = g₀) :
    let t := min (min (‖g₀‖ ^ 2) (‖g₁‖ ^ 2))
      (min (‖g₂‖ ^ 2) (‖g₃‖ ^ 2))
    c ^ 2 * t ≤ ‖x‖ ^ 2 ∧
      (‖x‖ ^ 2 = c ^ 2 * t ↔
        g₁ = g₀ ∧ g₂ = g₀ ∧ g₃ = g₀ ∧ x = c • g₀) := by
  intro t
  have ht₀ : t ≤ ‖g₀‖ ^ 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have ht₁ : t ≤ ‖g₁‖ ^ 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have ht₂ : t ≤ ‖g₂‖ ^ 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have ht₃ : t ≤ ‖g₃‖ ^ 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hmin : 10000 * c * t ≤
      r₀ * ‖g₀‖ ^ 2 + r₁ * ‖g₁‖ ^ 2 +
      r₂ * ‖g₂‖ ^ 2 + r₃ * ‖g₃‖ ^ 2 := by
    rw [← hr, add_mul, add_mul, add_mul]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ht₀ hr₀.le)
      (mul_le_mul_of_nonneg_left ht₁ hr₁.le))
      (mul_le_mul_of_nonneg_left ht₂ hr₂.le))
      (mul_le_mul_of_nonneg_left ht₃ hr₃.le)
  let gap := 200 * ⟪x, s⟫ - c * ‖s‖ ^ 2 - 10000 * c * t
  have hgap : Q ≤ gap := by
    dsimp only [gap]
    linarith only [hinterp, hrow, hmin]
  have hcg := mul_nonneg hc.le (hQ.trans hgap)
  have h100 : (0 : ℝ) < 100 := by linarith
  have hid : 10000 * (‖x‖ ^ 2 - c ^ 2 * t) =
      ‖(100 : ℝ) • x - c • s‖ ^ 2 + c * gap := by
    dsimp only [gap]
    simp only [norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos h100, abs_of_pos hc]
    ring
  have hsq := sq_nonneg ‖(100 : ℝ) • x - c • s‖
  refine ⟨?_, ?_⟩
  · linarith only [hid, hcg, hsq]
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at hid
    have hcg0 : c * gap = 0 := by
      linarith only [hid, hcg, hsq]
    have hgap0 : gap = 0 :=
      (mul_eq_zero.mp hcg0).resolve_left hc.ne'
    have hQ0 : Q = 0 := by linarith only [hQ, hgap, hgap0]
    obtain ⟨h₁, h₂, h₃⟩ := hker hQ0
    have heq : (100 : ℝ) • x = c • s := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [hid, hcg0]
    refine ⟨h₁, h₂, h₃, ?_⟩
    rw [h₁, h₂, h₃, ← add_smul, ← add_smul, ← add_smul,
      show (9 : ℝ) + 23 + 49 + 19 = 100 by ring] at hs
    have hz : (100 : ℝ) • (x - c • g₀) = 0 := by
      rw [smul_sub, heq, hs, smul_comm c (100 : ℝ), sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left h100.ne')
  · rintro ⟨h₁, h₂, h₃, hx⟩
    simp only [t, h₁, h₂, h₃, hx, min_self, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc, mul_pow]

end Convex19