import AstraLive.PacketTools

open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier.PacketAux

variable {L Ω : Set ℝ} {a δ τ K C D : ℝ}

lemma main_error (R : Row L Ω a δ τ K C) (P : Family) (hC : 0 < C) (p : ℕ)
    (hD : 0 < D) (hd : ∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ,
      (1 + w * |x - a|) ^ p * ‖P.W a t w x‖ ≤ D)
    (x : ℝ) (hx : x ∈ L) :
    rad x ^ p * ‖(if x = a then (1 : ℂ) else 0) - mainTerm R P x‖ ≤ C * (2^p * D) := by
  by_cases hn : |x| ≤ 2 * rad a
  · rw [exact_main R P x (R.win.near x hx hn), sub_self, norm_zero, mul_zero]
    positivity
  have hne : x ≠ a := by
    intro h
    subst x
    unfold rad at hn
    linarith [abs_nonneg a]
  have hfar : rad x ≤ 2 * (1 + 1 * |x - a|) := by
    unfold rad at *
    linarith [abs_sub_abs_le_abs_sub x a]
  rw [ite_eq_right hne, zero_sub, norm_neg, mainTerm, lin_apply]
  apply scale_norm _ R.size (by positivity) (pow_nonneg (rad_pos x).le p)
    (fun j => P.W a (R.u j) 1 x)
  intro j _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos _).le hfar p)
    (norm_nonneg _)).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd a (R.u j) 1 zero_lt_one le_rfl x) (by positivity)

lemma correction_error (R : Row L Ω a δ τ K C) (P : Family) (hC : 0 < C) (p : ℕ)
    (hD : 0 < D) (hd : ∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ,
      (1 + w * |x - a|) ^ p * ‖P.W a t w x‖ ≤ D)
    (x : ℝ) :
    rad x ^ p * ‖correction R P x‖ ≤
      factor P K C * rad a ^ 2 * ((K * rad a ^ τ)^p * D) := by
  have hw := R.win.wpos
  have hw' : 1 ≤ R.win.w⁻¹ := (one_le_inv₀ hw).mpr R.win.wmax
  have hrad : rad x ≤ R.win.w⁻¹ * (1 + R.win.w * |x - 0|) := by
    rw [sub_zero, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    exact add_le_add hw' le_rfl
  have hbig := hw'.trans R.win.wmin
  have hp : 0 < K * rad a ^ τ := zero_lt_one.trans_le hbig
  rw [correction, lin_apply]
  apply scale_norm _ (coeff_total R P hC) (by positivity) (pow_nonneg (rad_pos x).le p)
    (fun y => P.W 0 y R.win.w x)
  intro y _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos _).le hrad p)
    (norm_nonneg _)).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) R.win.wmin p)
    (hd 0 y R.win.w hw R.win.wmax x) (by positivity) (by positivity)

lemma defect (P : Family) (hC : 0 < C) (hK : 1 ≤ K) (ht : 0 < τ) (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, ∀ R : Row L Ω a δ τ K C, ∀ x ∈ L,
      rad x ^ p * ‖(if x = a then (1 : ℂ) else 0) - packet R P x‖ ≤
        B * rad a ^ 2 * (rad a ^ τ)^p := by
  obtain ⟨D,hD,hd⟩ := P.decay p
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hF := factor_pos P hK hC
  refine ⟨C * (2^p * D) + factor P K C * K^p * D, by positivity, ?_⟩
  intro a R x hx
  have h₁ := main_error R P hC p hD hd x hx
  have h₂ := correction_error R P hC p hD hd x
  have hpow : 1 ≤ rad a ^ 2 * (rad a ^ τ)^p :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (rad_one _))
      (one_le_pow₀ (Real.one_le_rpow (rad_one _) ht.le))
  have h₃ := h₁.trans (le_mul_of_one_le_right (by positivity) hpow)
  rw [packet, sub_apply, sub_sub_eq_add_sub, add_sub_right_comm]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (rad_pos x).le p)).trans
  rw [mul_add]
  exact (add_le_add h₃ h₂).trans_eq (by ring)

lemma growth (P : Family) (hC : 0 < C) (hK : 1 ≤ K) (ht : τ < 1) (p k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ m : ℕ, ∀ a : ℝ, ∀ R : Row L Ω a δ τ K C,
      SchwartzMap.seminorm ℂ p k (packet R P) ≤ B * rad a ^ m := by
  obtain ⟨D, hD, q, hd⟩ := P.growth p k
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hF := factor_pos P hK hC
  refine ⟨(C + factor P K C) * D * (4*K)^q, by positivity, q+2, ?_⟩
  intro a R
  have hra := rad_one a
  have hrp := rad_pos a
  have hrK : rad a ≤ K * rad a := le_mul_of_one_le_left hrp.le hK
  have hmax := R.win.tmax
  have hmin : R.win.w⁻¹ ≤ K * rad a :=
    R.win.wmin.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hra ht.le).trans_eq (Real.rpow_one _)) hk.le)
  let semin : Seminorm ℂ Test := SchwartzMap.seminorm ℂ p k
  let M := D * (4 * K * rad a)^q
  have hM : 0 ≤ M := by unfold M; positivity
  have h₁ : semin (mainTerm R P) ≤ C * M := by
    apply lin_seminorm _ R.size hM
    intro j _
    apply (hd a (R.u j) 1 zero_lt_one le_rfl).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_one]
    change rad a + _ + _ ≤ _
    linarith [R.width j]
  have h₂ : semin (correction R P) ≤ factor P K C * rad a ^ 2 * M := by
    apply lin_seminorm _ (coeff_total R P hC) hM
    intro y hy
    apply (hd 0 y R.win.w R.win.wpos R.win.wmax).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply pow_le_pow_left₀ (by have := R.win.wpos; positivity)
    rw [abs_zero]
    linarith [R.win.band y hy]
  apply (map_sub_le_add semin (mainTerm R P) (correction R P)).trans
  have h₃ := h₁.trans (le_mul_of_one_le_right (mul_nonneg hC.le hM)
    (show 1 ≤ rad a ^ 2 from one_le_pow₀ hra))
  exact (add_le_add h₃ h₂).trans_eq (by unfold M; ring)

end AsymmetricFourier.PacketAux
