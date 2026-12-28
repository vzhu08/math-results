import AstraLive.Common

open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier.PacketAux

structure Family where
  ψ : ℝ → ℂ
  A : ℂ
  W : ℝ → ℝ → ℝ → Test
  ψ0 : ψ 0 = 1
  hA : A ≠ 0
  value : ∀ a t x : ℝ, W a t 1 x =
    Complex.exp ((2 : ℂ) * Real.pi * Complex.I * t * x) * ψ (x - a)
  center : ∀ t w : ℝ, 0 < w → w ≤ 1 → 𝓕 (W 0 t w) t = A
  support : ∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ, w ≤ |x - t| → 𝓕 (W a t w) x = 0
  peak : ℝ
  peak_pos : 0 < peak
  bound : ∀ a t x : ℝ, ‖𝓕 (W a t 1) x‖ ≤ peak
  decay : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a t w : ℝ, 0 < w → w ≤ 1 →
    ∀ x : ℝ, (1 + w * |x - a|) ^ N * ‖W a t w x‖ ≤ C
  growth : ∀ p k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ a t w : ℝ, 0 < w → w ≤ 1 →
    SchwartzMap.seminorm ℂ p k (W a t w) ≤ C * (1 + |a| + |t| + w⁻¹) ^ q

structure Row (L Ω : Set ℝ) (a δ τ K C : ℝ) where
  win : Window L Ω a δ τ K
  n : ℕ
  z : Fin n → ℂ
  u : Fin n → ℝ
  width : ∀ j, |u j| ≤ win.T / 2
  size : (∑ j, ‖z j‖) ≤ C
  exactAt : ∀ x ∈ win.E, (∑ j, z j * Complex.exp
    ((2 : ℂ) * Real.pi * Complex.I * u j * x)) = if x = a then 1 else 0

variable {ι : Type}

def lin (S : Finset ι) (z : ι → ℂ) (f : ι → Test) : Test :=
  ∑ j ∈ S, z j • f j

lemma lin_apply (S : Finset ι) (z : ι → ℂ) (f : ι → Test) (x : ℝ) :
    lin S z f x = ∑ j ∈ S, z j * f j x := by
  simp only [lin, sum_apply, smul_apply, smul_eq_mul]

lemma lin_fourier (S : Finset ι) (z : ι → ℂ) (f : ι → Test) (x : ℝ) :
    𝓕 (lin S z f) x = ∑ j ∈ S, z j * 𝓕 (f j) x := by
  simp only [lin, fourier_sum, fourier_smul, sum_apply,
    smul_apply, smul_eq_mul]

lemma weighted (S : Finset ι) {z : ι → ℂ} {C B : ℝ} (hz : ∑ j ∈ S, ‖z j‖ ≤ C)
    (hB : 0 ≤ B) (g : ι → ℝ) (h : ∀ j ∈ S, g j ≤ B) :
    ∑ j ∈ S, ‖z j‖ * g j ≤ C * B := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hz hB)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _)

lemma scale_norm (S : Finset ι) {z : ι → ℂ} {C B R : ℝ} (hz : ∑ j ∈ S, ‖z j‖ ≤ C)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (g : ι → ℂ) (h : ∀ j ∈ S, R * ‖g j‖ ≤ B) :
    R * ‖∑ j ∈ S, z j * g j‖ ≤ C * B := by
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hR)
  rw [Finset.mul_sum]
  apply le_trans _ (weighted S hz hB _ h)
  exact Finset.sum_le_sum fun j _ => by rw [norm_mul, mul_left_comm]

lemma lin_seminorm (S : Finset ι) {z : ι → ℂ} {C B : ℝ} (hz : ∑ j ∈ S, ‖z j‖ ≤ C)
    (hB : 0 ≤ B) (f : ι → Test) (p : Seminorm ℂ Test) (h : ∀ j ∈ S, p (f j) ≤ B) :
    p (lin S z f) ≤ C * B := by
  apply le_trans _ (weighted S hz hB (fun j => p (f j)) h)
  unfold lin
  clear hz h
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (map_add_le_add p _ _).trans (add_le_add (map_smul_eq_mul p (z j) (f j)).le ih)

variable {L Ω : Set ℝ} {a δ τ K C : ℝ}

def mainTerm (R : Row L Ω a δ τ K C) (P : Family) :=
  lin Finset.univ R.z (fun j => P.W a (R.u j) 1)

def coeff (R : Row L Ω a δ τ K C) (P : Family) (y : ℝ) :=
  𝓕 (mainTerm R P) y / P.A

def correction (R : Row L Ω a δ τ K C) (P : Family) :=
  lin R.win.B (coeff R P) (fun y => P.W 0 y R.win.w)

def packet (R : Row L Ω a δ τ K C) (P : Family) :=
  mainTerm R P - correction R P

lemma exact_main (R : Row L Ω a δ τ K C) (P : Family) (x : ℝ) (hx : x ∈ R.win.E) :
    mainTerm R P x = if x = a then 1 else 0 := by
  rw [mainTerm, lin_apply]
  simp_rw [P.value, ← mul_assoc]
  rw [← Finset.sum_mul, R.exactAt x hx]
  by_cases h : x = a
  · simp [h, P.ψ0]
  simp [h]

lemma fourier_zero (R : Row L Ω a δ τ K C) (P : Family) (x : ℝ) (hx : x ∈ Ω) :
    𝓕 (packet R P) x = 0 := by
  have ho (y : ℝ) (hy : y ∈ R.win.B) (hne : y ≠ x) :
      coeff R P y * 𝓕 (P.W 0 y R.win.w) x = 0 := by
    rw [P.support _ _ _ R.win.wpos R.win.wmax x (R.win.apart x hx y hy hne.symm), mul_zero]
  rw [packet, fourier_sub, sub_apply, correction, lin_fourier]
  by_cases hb : x ∈ R.win.B
  · rw [Finset.sum_eq_single_of_mem x hb ho, P.center _ _ R.win.wpos R.win.wmax,
      coeff, div_mul_cancel₀ _ P.hA, sub_self]
  rw [Finset.sum_eq_zero (fun y hy => ho y hy (fun h => hb (h ▸ hy))), sub_zero,
    mainTerm, lin_fourier]
  apply Finset.sum_eq_zero
  intro j _
  have hs : 1 ≤ |x - R.u j| := by
    linarith [R.win.outside x hx hb, R.width j, abs_sub_abs_le_abs_sub x (R.u j)]
  rw [P.support _ _ _ zero_lt_one le_rfl _ hs, mul_zero]

def factor (P : Family) (K C : ℝ) := K * (C * P.peak / ‖P.A‖)

lemma factor_pos (P : Family) (hK : 1 ≤ K) (hC : 0 < C) :
    0 < factor P K C := by
  unfold factor
  exact mul_pos (zero_lt_one.trans_le hK) (div_pos (mul_pos hC P.peak_pos)
    (norm_pos_iff.mpr P.hA))

lemma coeff_total (R : Row L Ω a δ τ K C) (P : Family) (hC : 0 < C) :
    ∑ y ∈ R.win.B, ‖coeff R P y‖ ≤ factor P K C * rad a ^ 2 := by
  have h (y : ℝ) : ‖𝓕 (mainTerm R P) y‖ ≤ C * P.peak := by
    rw [mainTerm, lin_fourier]
    have H := scale_norm Finset.univ R.size P.peak_pos.le zero_le_one
      (fun j => 𝓕 (P.W a (R.u j) 1) y) (fun j _ => by
        rw [one_mul]
        exact P.bound _ _ _)
    simpa only [one_mul] using H
  have hcoeff (y : ℝ) : ‖coeff R P y‖ ≤ C * P.peak / ‖P.A‖ := by
    rw [coeff, norm_div]
    exact div_le_div_of_nonneg_right (h y) (norm_nonneg _)
  have hb := R.win.B.sum_le_card_nsmul (fun y => ‖coeff R P y‖) _ (fun y _ => hcoeff y)
  rw [nsmul_eq_mul] at hb
  apply hb.trans
  unfold factor
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right R.win.size
    (div_nonneg (mul_nonneg hC.le P.peak_pos.le) (norm_nonneg _))

end AsymmetricFourier.PacketAux
