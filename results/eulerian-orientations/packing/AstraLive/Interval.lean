import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace PortInterval

def harmonic (z : ℝ) (j : ℕ) := z^j / (2 * j)
def term (N : ℕ → ℝ) (q z : ℝ) (j : ℕ) :=
  N j * ((q⁻¹)^j / (2 * j) * z^j)

theorem damp (q a z : ℝ) (hq : 3 ≤ q) (ha : 1 < a) (haq : a ≤ q)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (j : ℕ) (hj : 0 < j) :
    harmonic z j ≤ a^j * ((q⁻¹)^j / (2 * j) * z^j) + (1-a/q)/2 := by
  have q0 : 0 < q := by linarith
  have a0 : 0 < a := by linarith
  have hx : a/q ≤ 1 := (div_le_one q0).mpr haq
  have aux (m : ℕ) : 1 - (a/q)^m ≤ m * (1-a/q) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := mul_le_of_le_one_left (sub_nonneg.mpr hx) (pow_le_one₀
        (by positivity : 0 ≤ a/q) hx (n := m))
      rw [pow_succ,Nat.cast_succ]
      linarith
  have hb := (mul_le_of_le_one_left (sub_nonneg.mpr
    (pow_le_one₀ (by positivity : 0 ≤ a/q) hx (n := j))) (pow_le_one₀ hz hz'
      (n := j))).trans (aux j)
  rw [div_eq_mul_inv a q,mul_pow] at hb
  unfold harmonic
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2*(j:ℝ))).mp
  rw [div_mul_cancel₀ _ (by positivity)]
  have eq : (a^j * ((q⁻¹)^j / (2 * j) * z^j)) * (2 * j) =
      a^j * (q⁻¹)^j * z^j := by field_simp
  rw [add_mul,eq]
  rw [div_eq_mul_inv a q]
  linarith

private theorem noise (q z b : ℝ) (hq : 3 ≤ q) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (hb : 0 ≤ b) (K k : ℕ) (hK : 0 < K) (hk : K ≤ k) :
    b * (2*q^k) * ((q⁻¹)^(2*k) / (2 * ((2*k : ℕ) : ℝ)) * z^(2*k)) ≤
      b/K*((q⁻¹)^k - (q⁻¹)^(k+1)) := by
  have q0 : 0 < q := by linarith
  have k0 : 0 < k := hK.trans_le hk
  have inv : q⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; linarith
  have diff : 1 / (2 * (k:ℝ)) ≤ (1-q⁻¹) / K := by
    calc
      _ ≤ 1 / (2 * (K:ℝ)) := by gcongr
      _ = (1/2) / K := by ring
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ b * (2*q^k) * ((q⁻¹)^(2*k) / (2 * ((2*k : ℕ) : ℝ)) * 1) := by
        have := pow_le_one₀ hz hz' (n := 2*k)
        gcongr
    _ = b * (q⁻¹)^k * (1 / (2 * (k:ℝ))) := by
      rw [show (2*k:ℕ) = k+k by omega,pow_add]
      push_cast
      rw [inv_pow,show (k:ℝ)+k = 2*k by ring]
      field_simp
    _ ≤ b * (q⁻¹)^k * ((1-q⁻¹) / K) := mul_le_mul_of_nonneg_left diff (by positivity)
    _ = _ := by rw [pow_succ]; ring

private theorem ratio (q z : ℝ) (hq : 0 < q) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (j : ℕ) (hj : 0 < j) :
    ∃ c : ℝ, 0 ≤ c ∧ c*q ≤ 1 ∧
      c * ((q⁻¹)^j / (2*j) * z^j) =
      (q⁻¹)^(j+1) / (2 * ((j+1 : ℕ) : ℝ)) * z^(j+1) := by
  refine ⟨z/q * j/(j+1),by positivity,?_,?_⟩
  · rw [show z/q * j/(j+1) * q = z*j/(j+1) by field_simp]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) j) hz']
  · rw [pow_succ,pow_succ]
    push_cast
    field_simp

theorem interval (N : ℕ → ℝ) (q a z b : ℝ) (hq : 3 ≤ q) (ha : 1 < a) (haq : a ≤ q)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ b)
    (trace : ∀ (c : ℝ), 0 ≤ c → c * q ≤ 1 → ∀ k : ℕ, 0 < k →
      a^(2*k) + c * a^(2*k+1) - b * (2*q^k) ≤ N (2*k) + c * N (2*k+1))
    (K T : ℕ) (hK : 0 < K) (hT : K ≤ T) :
    (∑ j ∈ Ico (2*K) (2*T), harmonic z j) ≤
      (∑ j ∈ Ico (2*K) (2*T), term N q z j) +
      (T-K : ℝ)*(1-a/q) + b/K*((q⁻¹)^K - (q⁻¹)^T) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have k0 := hK.trans_le hk
    have h₀ : 2*K ≤ 2*k := by omega
    have h₁ : 2*K ≤ 2*k+1 := by omega
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_Ico_succ_top h₁, sum_Ico_succ_top h₀,
      sum_Ico_succ_top h₁, sum_Ico_succ_top h₀,Nat.cast_add,Nat.cast_one]
    have pair : harmonic z (2*k) + harmonic z (2*k+1) ≤
        term N q z (2*k) + term N q z (2*k+1) + (1-a/q) +
          b/K*((q⁻¹)^k - (q⁻¹)^(k+1)) := by
      have hj : 0 < 2*k := by omega
      have q0 : 0 < q := by linarith
      obtain ⟨c,hc,hcq,he⟩ := ratio q z q0 hz hz' (2*k) hj
      have ht := mul_le_mul_of_nonneg_right (trace c hc hcq k k0)
        (by positivity : 0 ≤ (q⁻¹)^(2*k) / (2 * ((2*k:ℕ):ℝ)) * z^(2*k))
      have d := damp q a z hq ha haq hz hz' (2*k+1) (by omega)
      unfold term
      rw [← he] at d ⊢
      linarith only [d,damp q a z hq ha haq hz hz' (2*k) hj,ht,
        noise q z b hq hz hz' hb K k hK hk]
    linarith only [pair,ih]

end PortInterval
