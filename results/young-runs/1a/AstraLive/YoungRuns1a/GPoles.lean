import AstraLive.YoungRuns1a.GJetOrigin
import AstraLive.YoungRuns1a.GJetPair

noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open scoped ComplexConjugate

def rateP : ℂ := (1 + GExact.k)/2
def rateN : ℂ := (1 - GExact.k)/2

theorem rates_add : rateP + rateN = 1 := by unfold rateP rateN; ring

theorem rates_mul : rateP * rateN = 1 := by
  unfold rateP rateN
  linear_combination -GExact.k_sq / 4

theorem rates_ne : rateP - rateN ≠ 0 := by
  rw [show rateP-rateN = GExact.k by unfold rateP rateN; ring]
  intro he
  have h := GExact.k_sq
  norm_num [he] at h

theorem rates_norm : ‖rateP‖ = 1 ∧ ‖rateN‖ = 1 := by
  have he : conj rateP = rateN := by
    have ht : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
    simp [rateP,rateN,GExact.k,sub_eq_add_neg,ht]
  have hn : ‖rateP‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,he,rates_mul,Complex.ofReal_one]
  have hp : ‖rateP‖ = 1 := by nlinarith [norm_nonneg rateP]
  exact ⟨hp,by rw [← he,Complex.norm_conj,hp]⟩

theorem rateP_ne : rateP ≠ 0 := norm_ne_zero_iff.mp (by rw [rates_norm.1]; exact one_ne_zero)
theorem rateN_ne : rateN ≠ 0 := norm_ne_zero_iff.mp (by rw [rates_norm.2]; exact one_ne_zero)

theorem cycle_poles (n : ℕ) :
    (cycleCoeff n : ℂ) = (rateN * rateP^n - rateP * rateN^n) / (rateP-rateN) := by
  have hr (x y : ℂ) (ha : x+y = 1) (hm : x*y = 1) (i : ℕ) :
      x^(i+2) = x^(i+1) - x^i := by
    rw [pow_add,pow_succ]
    linear_combination x^i * (x * ha - hm)
  induction n using Nat.twoStepInduction with
  | zero =>
    norm_num [cycleCoeff]
    field_simp [rates_ne]
    ring
  | one => simp [cycleCoeff,mul_comm]
  | more n h k =>
    rw [cycle_step,Int.cast_sub,h,k,hr _ _ rates_add rates_mul,
      hr rateN rateP (by rw [add_comm,rates_add]) (by rw [mul_comm,rates_mul])]
    ring

def polePart (t v r : ℂ) := t * waveD t v * (1 - t*v*r) / (rateP-rateN)

theorem pole_factor (t v : ℂ) (n : ℕ) :
    wallFactor t n v =
      polePart t v rateN * rateP^n - polePart t v rateP * rateN^n := by
  rw [wallFactor,cycle_poles,cycle_poles,pow_succ,pow_succ]
  simp only [polePart]
  have he := rates_mul
  rw [mul_left_comm rateN (rateP^n),mul_left_comm rateP (rateN^n),he,mul_comm rateN rateP,he]
  ring

theorem outer_inverse_small : ‖(outerRoot (1/2) 1 1)⁻¹‖ ≤ 1/2 := by
  rw [norm_inv, inv_le_comm₀ (by linarith [outer_large]) (by norm_num)]
  norm_num
  linarith [outer_large]

theorem inner_den : runDen (1/2 * innerRoot (1/2) 1 1) ≠ 0 := by
  rw [inner_center, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
  exact den_real_ne _

end YoungRuns1a.GJet
