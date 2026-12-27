import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LogMoment

noncomputable section

def coeffBound (b : ℝ) := b*(b+1)/2

def errorBound (b c D : ℝ) :=
  (2:ℝ)^b * D + (1 + coeffBound b) * ((coeffBound b + D) * c^2) +
    b * |c| * coeffBound b

theorem errorBound_pos {b D : ℝ} (hb : 0 < b) (hD : 0 < D) (c : ℝ) :
    0 < errorBound b c D := by
  unfold errorBound coeffBound
  positivity

private theorem coeff_le {p b : ℝ} (hp : 0 < p) (hpb : p ≤ b) :
    |p*(p-1)/2| ≤ coeffBound b ∧ |p*(p+1)/2| ≤ coeffBound b := by
  have hb := hp.trans_le hpb
  have h0 := mul_nonneg hp.le hp.le
  have h1 := mul_le_mul hpb (by linarith : p+1 ≤ b+1) (by linarith : 0 ≤ p+1) hb.le
  unfold coeffBound
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith only [hp, h0, h1]

theorem shift_small {ρ s c : ℝ} (hr : 0 ≤ ρ) (hρ : ρ ≤ 1/2)
    (he : ρ ≤ 1/(2*(|c|+1))) (hs : 0 ≤ s) (hsρ : s ≤ ρ^2) :
    s ≤ ρ ∧ |-(c*s)| ≤ 1/2 := by
  have hsr : s ≤ ρ := by linarith only [hsρ, hr, mul_le_mul_of_nonneg_right hρ hr]
  refine ⟨hsr, ?_⟩
  rw [abs_neg, abs_mul, abs_of_nonneg hs]
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*(|c|+1))).mp he
  linarith only [h, hr, mul_le_mul_of_nonneg_left hsr (abs_nonneg c)]

theorem product_error {p b c D ρ s A : ℝ} (hp : 0 < p) (hpb : p ≤ b)
    (hD : 0 < D) (hρ : ρ ≤ 1/2) (hs : 0 ≤ s) (hsρ : s ≤ ρ)
    (hu : |-(c*s)| ≤ 1/2)
    (ht : ∀ z : ℝ, |z| ≤ 1/2 →
      |(1+z)^p - (1 + p*z + (p*(p-1)/2)*z^2)| ≤ D * |z| * z^2)
    (hA : |A - (1 + (p*(p+1)/2)*s)| ≤ D * ρ * s) :
    |(1-c*s)^p * A - 1 - (p^2/2 - (c-1/2)*p)*s| ≤ errorBound b c D * ρ * s := by
  let d := 1-c*s
  let B := p*(p+1)/2
  let K := coeffBound b
  have hb := hp.trans_le hpb
  have hK : 0 ≤ K := by unfold K coeffBound; positivity
  obtain ⟨hminus, hplus⟩ := coeff_le hp hpb
  have hd : 0 ≤ d := by unfold d; linarith only [(abs_le.mp hu).1]
  have hd2 : d ≤ 2 := by unfold d; linarith only [(abs_le.mp hu).2]
  have hpow : |d^p| ≤ (2:ℝ)^b := by
    rw [abs_of_nonneg (Real.rpow_nonneg hd p)]
    exact (Real.rpow_le_rpow hd hd2 hp.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpb)
  have hs2 : s^2 ≤ ρ*s := by simpa only [sq] using mul_le_mul_of_nonneg_right hsρ hs
  have hn : |d^p - 1 + p*c*s| ≤ (K+D)*c^2*(ρ*s) := by
    let z := -(c*s)
    have hz : z^2 ≤ c^2*(ρ*s) := by
      dsimp [z]
      rw [neg_sq, mul_pow]
      exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg c)
    have hd' : d^p - 1 + p*c*s =
        ((1+z)^p - (1 + p*z + (p*(p-1)/2)*z^2)) + (p*(p-1)/2)*z^2 := by
      rw [show d = 1+z by rfl]
      dsimp [z]
      ring
    rw [hd']
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    calc
      _ ≤ D*|z| * z^2 + K*z^2 :=
        add_le_add (ht z hu) (mul_le_mul_of_nonneg_right hminus (sq_nonneg z))
      _ ≤ (K+D)*z^2 := by
        have hu1 : |z| ≤ 1 := le_trans hu (by norm_num)
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 hD.le)
          (sq_nonneg z)
        linarith only [h]
      _ ≤ _ := by rw [mul_assoc (K+D)]; exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hB : |1+B*s| ≤ 1+K := by
    apply (abs_add_le _ _).trans
    rw [abs_one, abs_mul, abs_of_nonneg hs]
    exact add_le_add le_rfl ((mul_le_mul hplus (by linarith only [hsρ,hρ] : s ≤ 1) hs hK).trans
      (mul_one K).le)
  have ht' : |p*c*B| ≤ b*|c| * K := by
    rw [abs_mul, abs_mul, abs_of_pos hp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpb (abs_nonneg c)) hplus
      (abs_nonneg _) (by positivity)
  have hid : d^p * A - 1 - (p^2/2 - (c-1/2)*p)*s =
      d^p*(A - (1+B*s)) + (1+B*s)*(d^p - 1 + p*c*s) + -(p*c*B*s^2) := by
    unfold B
    ring
  rw [hid]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  rw [abs_neg, abs_mul, abs_mul (1+B*s), abs_mul (p*c*B), abs_of_nonneg (sq_nonneg s)]
  apply (add_le_add (add_le_add
    (mul_le_mul hpow hA (abs_nonneg _) (by positivity))
    (mul_le_mul hB hn (abs_nonneg _) (by positivity)))
    (mul_le_mul ht' hs2 (sq_nonneg _) (by positivity))).trans
  unfold errorBound
  dsimp [K]
  exact le_of_eq (by ring)

end
end LogMoment
