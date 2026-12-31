import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

namespace AstraLive
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def phase (a : ℝ) (x g : ℕ → E) (k : ℕ) : E :=
  (a - 1) • x k + (k : ℝ) • (x k - x (k-1) + (1/2 : ℝ) • g (k-1))

noncomputable def energy (a : ℝ) (x g : ℕ → E) (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  ‖phase a x g k‖ ^ 2 / 2 +
    (k : ℝ) * ((k : ℝ) + a - 1/2) * (F (k-1) - ‖g (k-1)‖ ^ 2 / 4)

noncomputable def weight (a : ℝ) (x g : ℕ → E) (F : ℕ → ℝ) (n : ℝ) (k : ℕ) : ℝ :=
  4 * n * energy a x g F k +
    2 * Real.sqrt n * (k : ℝ) * inner ℝ (g (k-1)) (phase a x g k)

end AstraLive

namespace AstraLive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma phase_step (a : ℝ) (x g : ℕ → E) (k : ℕ)
    (hs : ((k : ℝ) + a) • (x (k+1) - x k + g k) =
      (k : ℝ) • (x k - x (k-1) - (1/2 : ℝ) • (g k - g (k-1)))) :
    phase a x g (k+1) = phase a x g k - ((k : ℝ) + a - 1/2) • g k := by
  simp only [phase, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← sub_eq_zero]
  calc
    _ = ((k : ℝ) + a) • (x (k+1) - x k + g k) -
        (k : ℝ) • (x k - x (k-1) - (1/2 : ℝ) • (g k - g (k-1))) := by module
    _ = 0 := sub_eq_zero.mpr hs

private lemma phase_norm (z v : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖z - t • v‖ ^ 2 = ‖z‖ ^ 2 - 2 * (t * inner ℝ v z) + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ht, mul_pow] <;> ring

private lemma phase_pairing (a : ℝ) (ha : 3 ≤ a) (x g : ℕ → E) (F : ℕ → ℝ) (k : ℕ)
    (ho : F k + ‖g k‖ ^ 2 / 2 ≤ inner ℝ (g k) (x k))
    (hb : F k - F (k-1) + ‖g k - g (k-1)‖ ^ 2 / 2 ≤
      inner ℝ (g k) (x k - x (k-1))) :
    (a - 1) * (F k + ‖g k‖ ^ 2 / 2) +
      (k : ℝ) * (F k - F (k-1) +
        (‖g k - g (k-1)‖ ^ 2 + ‖g k‖ ^ 2 + ‖g (k-1)‖ ^ 2) / 4) ≤
      inner ℝ (g k) (phase a x g k) := by
  simp only [phase, inner_add_right, real_inner_smul_right]
  refine add_le_add (mul_le_mul_of_nonneg_left ho (by linarith only [ha]))
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
  rw [norm_sub_sq_real] at hb ⊢
  linarith only [hb]

private lemma phase_scalar (a k G H D F P Y Z : ℝ)
    (ha : 3 ≤ a) (hk : 0 ≤ k) (hG : 0 ≤ G) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hy : (a - 1) * (F + G / 2) + k * (F - P + (D + G + H) / 4) ≤ Y) :
    G + k ^ 2 * D ≤ 4 * ((Z / 2 + k * (k + a - 1/2) * (P - H / 4)) -
      ((Z - 2 * ((k + a - 1/2) * Y) + (k + a - 1/2) ^ 2 * G) / 2 +
        (k + 1) * (k + 1 + a - 1/2) * (F - G / 4))) := by
  have ht : 0 ≤ k + a - 1/2 := by linarith only [ha, hk]
  have hc : 0 ≤ (a - 3) * k + a * (a - 5/2) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ha) hk)
      (mul_nonneg (by linarith only [ha]) (by linarith only [ha]))
  have hd : 0 ≤ k * (a - 1/2) := mul_nonneg hk (by linarith only [ha])
  linarith only [mul_le_mul_of_nonneg_left hy ht, mul_nonneg hc hF,
    mul_nonneg hd hD, mul_nonneg hk hG]

lemma energy_step (a : ℝ) (ha : 3 ≤ a) (x g : ℕ → E) (F : ℕ → ℝ) (k : ℕ)
    (hf : ‖g k‖ ^ 2 / 2 ≤ F k)
    (ho : F k + ‖g k‖ ^ 2 / 2 ≤ inner ℝ (g k) (x k))
    (hb : F k - F (k-1) + ‖g k - g (k-1)‖ ^ 2 / 2 ≤
      inner ℝ (g k) (x k - x (k-1)))
    (hz : phase a x g (k+1) = phase a x g k - ((k : ℝ) + a - 1/2) • g k) :
    ‖g k‖ ^ 2 + (k : ℝ) ^ 2 * ‖g k - g (k-1)‖ ^ 2 ≤
      4 * (energy a x g F k - energy a x g F (k+1)) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht : 0 ≤ (k : ℝ) + a - 1/2 := by linarith only [ha, hk]
  have hF : 0 ≤ F k := le_trans (by positivity) hf
  simp only [energy, hz, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [phase_norm _ _ _ ht]
  exact phase_scalar a k _ _ _ _ _ _ _ ha hk (sq_nonneg _) (sq_nonneg _) hF
    (phase_pairing a ha x g F k ho hb)

end AstraLive

namespace AstraLive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma energy_lower (a : ℝ) (ha : 3 ≤ a) (x g : ℕ → E) (F : ℕ → ℝ) (k : ℕ)
    (hf : ‖g (k-1)‖ ^ 2 / 2 ≤ F (k-1)) :
    ‖phase a x g k‖ ^ 2 + (k : ℝ) ^ 2 * F (k-1) ≤ 2 * energy a x g F k := by
  have hc : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + a - 1/2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha]) (Nat.cast_nonneg _)
  have hF : 0 ≤ F (k-1) / 2 := by linarith only [hf, sq_nonneg ‖g (k-1)‖]
  have hb : F (k-1) / 2 ≤ F (k-1) - ‖g (k-1)‖ ^ 2 / 4 := by linarith only [hf]
  have h := mul_le_mul hc hb hF ((sq_nonneg _).trans hc)
  unfold energy
  linarith only [h]

lemma weight_nonneg (a : ℝ) (ha : 3 ≤ a) (x g : ℕ → E) (F : ℕ → ℝ)
    (n : ℝ) (hn : 1 ≤ n) (k : ℕ)
    (hf : ‖g (k-1)‖ ^ 2 / 2 ≤ F (k-1)) : 0 ≤ weight a x g F n k := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hl := energy_lower a ha x g F k hf
  have hg := mul_le_mul_of_nonneg_left hf (sq_nonneg (k : ℝ))
  have hc : 2 * ‖phase a x g k‖ ^ 2 + (k : ℝ) ^ 2 * ‖g (k-1)‖ ^ 2 ≤
      4 * energy a x g F k := by linarith only [hl, hg]
  have hs := sq_nonneg ‖(k : ℝ) • g (k-1) + Real.sqrt n • phase a x g k‖
  simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hn0] at hs
  have hz := mul_nonneg hn0 (sq_nonneg ‖phase a x g k‖)
  have hd := mul_nonneg (sub_nonneg.mpr hn)
    (mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg ‖g (k-1)‖))
  unfold weight
  linarith only [hs, hz, hd, mul_le_mul_of_nonneg_left hc hn0]

private lemma weight_young (n : ℝ) (hn : 0 ≤ n) (u v : E) :
    2 * Real.sqrt n * inner ℝ u v ≤ n * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hs := sq_nonneg ‖Real.sqrt n • u - v‖
  simp only [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt hn] at hs
  linarith only [hs]

lemma weight_step (a : ℝ) (ha : 3 ≤ a) (x g : ℕ → E) (F : ℕ → ℝ)
    (n : ℝ) (hn : 1 ≤ n) (k : ℕ)
    (hf : ‖g (k-1)‖ ^ 2 / 2 ≤ F (k-1))
    (hz : phase a x g (k+1) = phase a x g k - ((k : ℝ) + a - 1/2) • g k)
    (he : ‖g k‖ ^ 2 + (k : ℝ) ^ 2 * ‖g k - g (k-1)‖ ^ 2 ≤
      4 * (energy a x g F k - energy a x g F (k+1))) :
    weight a x g F n (k+1) + 2 * Real.sqrt n * ((k : ℝ)+1)^2 * ‖g k‖ ^ 2 ≤
      weight a x g F n k + 4 * energy a x g F k := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hl := energy_lower a ha x g F k hf
  have hF : 0 ≤ F (k-1) := le_trans (by positivity) hf
  have hp : ‖phase a x g k‖ ^ 2 ≤ 2 * energy a x g F k := by
    linarith only [hl, mul_nonneg (sq_nonneg (k : ℝ)) hF]
  have hy := weight_young n hn0 (g k) (phase a x g k)
  have hd := weight_young n hn0 ((k : ℝ) • (g k - g (k-1))) (phase a x g k)
  rw [real_inner_smul_left, inner_sub_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hd
  have ht : 0 ≤ (k : ℝ) + a - 1/2 - ((k : ℝ) + 1) := by linarith only [ha]
  have hs := mul_nonneg ht
    (show 0 ≤ 2 * Real.sqrt n * ((k : ℝ) + 1) * ‖g k‖ ^ 2 by positivity)
  unfold weight
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, hz, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [hy, hd, hp, hs, mul_le_mul_of_nonneg_left he hn0]

end AstraLive

namespace AstraLive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma accumulated_rate (N : ℕ) (n C m : ℝ) (V : ℕ → ℝ)
    (hn : n = (N : ℝ) + 1) (hm : 0 ≤ m)
    (hzero : V 0 = 4 * n * C) (hend : 0 ≤ V (N+1))
    (hs : ∀ k : ℕ, k < N+1 →
      V (k+1) + 2 * Real.sqrt n * ((k : ℝ)+1)^2 * m ≤ V k + 4 * C) :
    n ^ 2 * Real.sqrt n * m ≤ 12 * C := by
  have bound (k : ℕ) (hk : k ≤ N+1) :
      3 * V k + 2 * Real.sqrt n * (k : ℝ)^3 * m ≤ 12 * (n + (k : ℝ)) * C := by
    induction k with
    | zero =>
      rw [hzero, Nat.cast_zero]
      apply le_of_eq
      ring
    | succ k ih =>
      have cost : 2 * Real.sqrt n * ((k : ℝ)+1)^3 * m ≤
          2 * Real.sqrt n * (k : ℝ)^3 * m + 3 * (2 * Real.sqrt n * ((k : ℝ)+1)^2 * m) := by
        calc
          _ = 2 * Real.sqrt n * (k : ℝ)^3 * m + 3 * (2 * Real.sqrt n * ((k : ℝ)+1)^2 * m)
              - 2 * Real.sqrt n * (3 * (k : ℝ) + 2) * m := by ring
          _ ≤ _ := sub_le_self _ (by positivity)
      rw [Nat.cast_succ, show 12 * (n + ((k : ℝ) + 1)) * C =
        12 * (n + (k : ℝ)) * C + 12 * C by ring]
      have step : V k.succ + 2 * Real.sqrt n * ((k : ℝ)+1)^2 * m ≤ V k + 4 * C :=
        hs k hk
      linarith only [ih (Nat.le_of_succ_le hk), step, cost]
  have h := bound (N+1) le_rfl
  rw [Nat.cast_add, Nat.cast_one, ← hn] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * n by rw [hn]; positivity)
  calc
    _ = 2 * Real.sqrt n * n^3 * m := by ring
    _ ≤ 12 * (n + n) * C :=
      (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hend)).trans h
    _ = _ := by ring

lemma upper_bound
    (a : ℝ) (ha : 3 ≤ a) (x g : ℕ → E) (F : ℕ → ℝ)
    (hgap : ∀ k, ‖g k‖ ^ 2 / 2 ≤ F k)
    (hopt : ∀ k, F k + ‖g k‖ ^ 2 / 2 ≤ inner ℝ (g k) (x k))
    (hback : ∀ k, F k - F (k - 1) + ‖g k - g (k - 1)‖ ^ 2 / 2 ≤
      inner ℝ (g k) (x k - x (k - 1)))
    (hstep : ∀ k : ℕ, ((k : ℝ) + a) • (x (k+1) - x k + g k) =
      (k : ℝ) • (x k - x (k-1) - (1/2 : ℝ) • (g k - g (k-1))))
    (N : ℕ) :
    ((N : ℝ) + 1) ^ 2 * F N ≤ (a - 1) ^ 2 * ‖x 0‖ ^ 2 ∧
    ∃ i : ℕ, i ≤ N ∧
      ((N : ℝ) + 1) ^ 2 * Real.sqrt ((N : ℝ) + 1) * ‖g i‖ ^ 2 ≤
        6 * (a - 1) ^ 2 * ‖x 0‖ ^ 2 := by
  have hz (k : ℕ) := phase_step a x g k (hstep k)
  have he (k : ℕ) := energy_step a ha x g F k (hgap k) (hopt k) (hback k) (hz k)
  have hC : 2 * energy a x g F 0 = (a - 1)^2 * ‖x 0‖^2 := by
    simp only [energy, phase, Nat.cast_zero, zero_smul, zero_mul, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have bound (k : ℕ) : energy a x g F k ≤ energy a x g F 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h : 0 ≤ 4 * (energy a x g F k - energy a x g F k.succ) := by
        refine le_trans ?_ (he k)
        positivity
      linarith only [h, ih]
  constructor
  · have hl := energy_lower a ha x g F (N+1) (hgap _)
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hl
    rw [← hC]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      (hl.trans (mul_le_mul_of_nonneg_left (bound _) (by norm_num)))
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (N+1))
    (fun k => ‖g k‖ ^ 2) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  refine ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), ?_⟩
  let n := (N : ℝ) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hend := weight_nonneg a ha x g F n hn (N+1) (hgap _)
  calc
    _ ≤ 12 * energy a x g F 0 := by
      refine accumulated_rate N n _ _ (weight a x g F n) rfl (sq_nonneg _)
        (by simp [weight]) hend ?_
      intro k hk
      have hs := weight_step a ha x g F n hn k (hgap _) (hz k) (he k)
      have hm : ‖g i‖ ^ 2 ≤ ‖g k‖ ^ 2 := hmin k (Finset.mem_range.mpr hk)
      refine le_trans ?_ (hs.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (bound k) (by norm_num))))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = 6 * (2 * energy a x g F 0) := by ring
    _ = _ := by rw [hC]; ring

end AstraLive

theorem AstraLive.halfCorrection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (ha : 3 ≤ a) (x g : ℕ → E) (F : ℕ → ℝ)
    (hgap : ∀ k, ‖g k‖ ^ 2 / 2 ≤ F k)
    (hopt : ∀ k, F k + ‖g k‖ ^ 2 / 2 ≤ inner ℝ (g k) (x k))
    (hback : ∀ k, F k - F (k - 1) + ‖g k - g (k - 1)‖ ^ 2 / 2 ≤
      inner ℝ (g k) (x k - x (k - 1)))
    (hstep : ∀ k : ℕ, ((k : ℝ) + a) • (x (k+1) - x k + g k) =
      (k : ℝ) • (x k - x (k-1) - (1/2 : ℝ) • (g k - g (k-1))))
    (N : ℕ) :
    ((N : ℝ) + 1) ^ 2 * F N ≤ (a - 1) ^ 2 * ‖x 0‖ ^ 2 ∧
    ∃ i : ℕ, i ≤ N ∧
      ((N : ℝ) + 1) ^ 2 * Real.sqrt ((N : ℝ) + 1) * ‖g i‖ ^ 2 ≤
        6 * (a - 1) ^ 2 * ‖x 0‖ ^ 2 := by
  exact AstraLive.upper_bound a ha x g F hgap hopt hback hstep N
