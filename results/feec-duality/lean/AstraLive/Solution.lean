import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

open scoped InnerProductSpace

theorem SplineFlow.endpointDuality
    {E : Type} (P : E → E) (B : E → E → ℝ) (a b : E → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (proj : ∀ x, P (P x) = P x)
    (adj : ∀ x y, B (P x) y = B x (P y))
    (bound : ∀ x y, B x y ≤ a x * b y)
    (normA : ∀ x r, 0 ≤ r → (∀ y, B x y ≤ r * b y) → a x ≤ r)
    (normB : ∀ y r, 0 ≤ r → (∀ x, B x y ≤ a x * r) → b y ≤ r) :
    let da := ∀ x, P x = x → ∀ r : ℝ, 0 ≤ r →
      (∀ y, P y = y → B x y ≤ r * b y) → a x ≤ K * r
    let db := ∀ y, P y = y → ∀ r : ℝ, 0 ≤ r →
      (∀ x, P x = x → B x y ≤ a x * r) → b y ≤ K * r
    let pa := ∀ x, a (P x) ≤ K * a x
    let pb := ∀ y, b (P y) ≤ K * b y
    (da ↔ pa) ∧ (db ↔ pa) ∧ (pb ↔ pa) := by
  intro da db pa pb
  have ab : pa → pb := by
    intro h y
    refine normB (P y) (K * b y) (mul_nonneg hK (hb y)) ?_
    intro x
    calc
      B x (P y) = B (P x) y := (adj x y).symm
      _ ≤ a (P x) * b y := bound (P x) y
      _ ≤ K * a x * b y := mul_le_mul_of_nonneg_right (h x) (hb y)
      _ = a x * (K * b y) := by rw [mul_assoc, mul_left_comm]
  have ba : pb → pa := by
    intro h x
    refine normA (P x) (K * a x) (mul_nonneg hK (ha x)) ?_
    intro y
    calc
      B (P x) y = B x (P y) := adj x y
      _ ≤ a x * b (P y) := bound x (P y)
      _ ≤ a x * (K * b y) := mul_le_mul_of_nonneg_left (h y) (ha x)
      _ = K * a x * b y := by rw [mul_assoc, mul_left_comm]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨ba, ab⟩⟩
  · intro h x
    refine h (P x) (proj x) (a x) (ha x) ?_
    intro y hy
    rw [adj x y, hy]
    exact bound x y
  · intro h x hx r hr test
    refine normA x (K * r) (mul_nonneg hK hr) ?_
    intro y
    calc
      B x y = B x (P y) := by rw [← adj x y, hx]
      _ ≤ r * b (P y) := test (P y) (proj y)
      _ ≤ r * (K * b y) := mul_le_mul_of_nonneg_left (ab h y) hr
      _ = K * r * b y := by rw [mul_assoc, mul_left_comm]
  · intro h
    apply ba
    intro y
    refine h (P y) (proj y) (b y) (hb y) ?_
    intro x hx
    rw [← adj x y, hx]
    exact bound x y
  · intro h y hy r hr test
    refine normB y (K * r) (mul_nonneg hK hr) ?_
    intro x
    calc
      B x y = B (P x) y := by rw [adj x y, hy]
      _ ≤ a (P x) * r := test (P x) (proj x)
      _ ≤ K * a x * r := mul_le_mul_of_nonneg_right (h x) hr
      _ = a x * (K * r) := by rw [mul_assoc, mul_left_comm]

theorem SplineFlow.mixedNorm
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a u v : E) :
    ‖a‖ * |‖a + u + v‖ - ‖a + u‖ - ‖a + v‖ + ‖a‖| ≤
      4 * ‖u‖ * ‖v‖ := by
  let A := ‖a‖
  let B := ‖a + u‖
  let C := ‖a + v‖
  let D := ‖a + u + v‖
  have step (x z : E) : |‖x + z‖ - ‖x‖| ≤ ‖z‖ := by
    simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x + z) x
  have hDC : |D - C| ≤ ‖u‖ := by
    dsimp only [D, C]
    rw [add_right_comm a u v]
    exact step (a + v) u
  have hAB : |A - B| ≤ ‖u‖ := by
    rw [abs_sub_comm]
    exact step a u
  have hsum : |D + B - C - A| ≤ 2 * ‖u‖ := by
    rw [show D + B - C - A = (D - C) - (A - B) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add hDC hAB)
  have hprod : |(D + B - C - A) * (D - B)| ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul hsum (step (a + u) v) (abs_nonneg _)
      (mul_nonneg zero_le_two (norm_nonneg u))
  have hsq : D ^ 2 - B ^ 2 - C ^ 2 + A ^ 2 = 2 * ⟪u, v⟫_ℝ := by
    dsimp only [D, B, C, A]
    simp only [norm_add_sq_real, inner_add_left]
    ring
  have hid : (C + A) * (D - B - C + A) =
      2 * ⟪u, v⟫_ℝ - (D + B - C - A) * (D - B) := by
    rw [← hsq]
    ring
  have hinner : |2 * ⟪u, v⟫_ℝ| ≤ 2 * (‖u‖ * ‖v‖) := by
    rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) zero_le_two
  have hCA : A ≤ C + A := le_add_of_nonneg_left (norm_nonneg (a + v))
  calc
    A * |D - B - C + A| ≤ (C + A) * |D - B - C + A| :=
      mul_le_mul_of_nonneg_right hCA (abs_nonneg _)
    _ = |(C + A) * (D - B - C + A)| := by
      rw [abs_mul, abs_of_nonneg ((norm_nonneg a).trans hCA)]
    _ = |2 * ⟪u, v⟫_ℝ - (D + B - C - A) * (D - B)| := by rw [hid]
    _ ≤ 2 * (‖u‖ * ‖v‖) + 2 * ‖u‖ * ‖v‖ :=
      (abs_sub _ _).trans (add_le_add hinner hprod)
    _ = 4 * ‖u‖ * ‖v‖ := by ring
