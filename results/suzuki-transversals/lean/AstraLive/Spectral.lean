import AstraLive.Suzuki

open Finset
open scoped Classical
noncomputable section
namespace SuzukiTransversal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Bessel for two orthogonal vectors of equal length, without normalizing. -/
private lemma mode_bessel {ι : Type} [Fintype ι] (a u v : ι → ℝ)
    (horth : ∑ t, u t * v t = 0) (heq : ∑ t, v t ^ 2 = ∑ t, u t ^ 2) :
    (∑ t, a t * u t) ^ 2 + (∑ t, a t * v t) ^ 2 ≤
      (∑ t, a t ^ 2) * (∑ t, u t ^ 2) := by
  -- Apply Cauchy–Schwarz to a and the linear combination Uu + Vv.
  let U := ∑ t, a t * u t
  let V := ∑ t, a t * v t
  have hs : (∑ t, a t * (U * u t + V * v t)) = U ^ 2 + V ^ 2 := by
    calc
      _ = U * (∑ t, a t * u t) + V * (∑ t, a t * v t) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun t _ => by ring
      _ = _ := by rw [pow_two, pow_two]
  have hn : (∑ t, (U * u t + V * v t) ^ 2) = (∑ t, u t ^ 2) * (U ^ 2 + V ^ 2) := by
    calc
      _ = U ^ 2 * (∑ t, u t ^ 2) + V ^ 2 * (∑ t, v t ^ 2) +
          (2 * U * V) * (∑ t, u t * v t) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun t _ => by ring
      _ = _ := by rw [horth, heq]; ring
  by_cases hpos : 0 < U ^ 2 + V ^ 2
  · have h := sum_mul_sq_le_sq_mul_sq univ a (fun t => U * u t + V * v t)
    rw [hs, hn, pow_two (U ^ 2 + V ^ 2), ← mul_assoc] at h
    exact le_of_mul_le_mul_right h hpos
  · exact (le_of_not_gt hpos).trans (mul_nonneg
      (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Signed translation induced by the left action of (r,0). -/
private def modeRot (θ : ℕ) (χ : F → ℝ) (r : F) (g : F → ℝ) (x : F) : ℝ :=
  χ (r ^ θ * x) * g (x + r)

omit [Fintype F] [DecidableEq F] in
private lemma mode_char_sq (χ : F → ℝ) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (h0 : χ 0 = 1) (x : F) : χ x ^ 2 = 1 := by
  rw [pow_two, ← hχ, CharTwo.add_self_eq_zero, h0]

omit [DecidableEq F] in
private lemma modeRot_sq (θ : ℕ) (χ : F → ℝ) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (h0 : χ 0 = 1) (r : F) (g : F → ℝ) :
    (∑ x, (modeRot θ χ r g x) ^ 2) = ∑ x, g x ^ 2 := by
  simp only [modeRot, mul_pow, mode_char_sq χ hχ h0, one_mul]
  exact Equiv.sum_comp (Equiv.addRight r) (fun x => g x ^ 2)

omit [DecidableEq F] in
private lemma modeRot_orth (θ : ℕ) (χ : F → ℝ) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (r : F) (hr : χ (r ^ (θ+1)) = -1) (g : F → ℝ) :
    ∑ x, g x * modeRot θ χ r g x = 0 := by
  let w := fun x => g x * modeRot θ χ r g x
  have h : (∑ x, w x) = -(∑ x, w x) := by
    calc
      _ = ∑ x, w (x + r) := (Equiv.sum_comp (Equiv.addRight r) w).symm
      _ = _ := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun x _ => ?_
        dsimp only [w, modeRot]
        rw [CharTwo.add_cancel_right, mul_add, hχ, ← pow_succ, hr]
        ring
  change (∑ x, w x) = 0
  linarith only [h]

private lemma modeRot_comm (m : ℕ) (c : F) (χ : F → ℝ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (r : F) (g : F → ℝ) :
    modeOp (2^(m+1)) c χ (modeRot (2^(m+1)) χ r g) =
      modeRot (2^(m+1)) χ r (modeOp (2^(m+1)) c χ g) := by
  funext x
  unfold modeRot modeOp
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have phase (b : F) :
      χ (shift (2^(m+1)) b x t) * χ (r ^ (2^(m+1)) * (x + t)) =
      χ (r ^ (2^(m+1)) * x) * χ (shift (2^(m+1)) b (x + r) t) := by
    rw [← hχ, ← hχ]
    apply congrArg χ
    unfold shift
    rw [add_pow_char_pow x r 2 (m+1)]
    ring
  dsimp only
  rw [add_right_comm x t r, ← mul_assoc, add_mul, phase c, phase (c+1)]
  ring

private def modeWeight (θ : ℕ) (c : F) (χ : F → ℝ) (x t : F) : ℝ :=
  if t = 0 then 0 else χ (shift θ c x t) + χ (shift θ (c+1) x t)

omit [CharP F 2] in
private lemma mode_dot (θ : ℕ) (c : F) (χ : F → ℝ) (g : F → ℝ) (x : F) :
    (∑ t, modeWeight θ c χ x t * g (x + t)) = modeOp θ c χ g x := by
  have hz : modeWeight θ c χ x 0 = 0 := by simp [modeWeight]
  rw [← sum_erase_add univ _ (mem_univ (0 : F)), hz, zero_mul, add_zero]
  unfold modeOp
  refine sum_congr rfl fun t ht => ?_
  simp [modeWeight, (mem_erase.mp ht).1]

/-- The omitted zero step contributes four to the unrestricted row sum. -/
private lemma mode_mass (θ : ℕ) (c : F) (χ : F → ℝ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (h0 : χ 0 = 1) (hz : (∑ t : F, χ (t ^ (θ+1))) = 0) (x : F) :
    (∑ t, (modeWeight θ c χ x t) ^ 2) = 2 * ((Fintype.card F : ℝ) - 2) := by
  calc
    _ = ∑ t : F, (2 + 2 * χ (t ^ (θ+1)) - if t = 0 then 4 else 0) := by
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : t = 0
      · subst t
        simp [modeWeight, h0]
        ring
      have hshift : shift θ (c+1) x t = shift θ c x t + t ^ (θ+1) := by
        unfold shift
        ring
      have hprod : χ (shift θ c x t) * χ (shift θ (c+1) x t) = χ (t ^ (θ+1)) := by
        rw [← hχ, hshift, CharTwo.add_cancel_left]
      simp only [modeWeight, ht, ↓reduceIte, sub_zero]
      rw [add_sq, mode_char_sq χ hχ h0,
        mode_char_sq χ hχ h0, mul_assoc, hprod]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hz]
      simp
      ring

theorem mode_bound (m : ℕ) (c : F) (χ : F → ℝ)
    (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (h0 : χ 0 = 1)
    (hz : (∑ t : F, χ (t^(2^(m+1)+1))) = 0)
    (hr : ∃ r : F, χ (r^(2^(m+1)+1)) = -1)
    (g : F → ℝ) :
    (∑ x, (modeOp (2^(m+1)) c χ g x)^2) ≤
      ((Fintype.card F : ℝ) - 1)^2 * ∑ x, g x ^ 2 := by
  obtain ⟨r, hr⟩ := hr
  let θ := 2 ^ (m+1)
  let R := modeRot θ χ r g
  have horth : (∑ y, g y * R y) = 0 := modeRot_orth θ χ hχ r hr g
  have hnorm : (∑ y, R y ^ 2) = ∑ y, g y ^ 2 := modeRot_sq θ χ hχ h0 r g
  have hcomm : modeOp θ c χ R = modeRot θ χ r (modeOp θ c χ g) :=
    modeRot_comm m c χ hχ r g
  -- Each row is indexed by the displacement t, so translate both test vectors by x.
  have row (x : F) :
      (modeOp θ c χ g x) ^ 2 + (modeOp θ c χ R x) ^ 2 ≤
        2 * ((Fintype.card F : ℝ) - 2) * (∑ y, g y ^ 2) := by
    have htrans (f : F → ℝ) : (∑ t, f (x + t)) = ∑ t, f t :=
      Equiv.sum_comp (Equiv.addLeft x) f
    have hgu := htrans (fun y => g y ^ 2)
    have hrv := htrans (fun y => R y ^ 2)
    have ho := htrans (fun y => g y * R y)
    have hb := mode_bessel (modeWeight θ c χ x) (fun t => g (x+t)) (fun t => R (x+t))
      (ho.trans horth) (hrv.trans (hnorm.trans hgu.symm))
    rw [mode_dot θ c χ g, mode_dot θ c χ R, mode_mass θ c χ hχ h0 hz, hgu] at hb
    exact hb
  have h := sum_le_sum (s := univ) (fun x _ => row x)
  rw [sum_add_distrib, hcomm, modeRot_sq θ χ hχ h0, sum_const, card_univ, nsmul_eq_mul] at h
  have hg : 0 ≤ ∑ y, g y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  change (∑ x, (modeOp θ c χ g x)^2) ≤ _
  linarith only [h, hg]

end SuzukiTransversal
