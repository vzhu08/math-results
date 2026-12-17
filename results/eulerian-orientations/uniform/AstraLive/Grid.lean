import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Real Filter
namespace PortScale

def base (n : ℕ) := Nat.findGreatest (fun i => i^100 ≤ n) n

theorem bracket (n : ℕ) : base n ^ 100 ≤ n ∧ n < (base n + 1)^100 := by
  constructor
  · exact Nat.findGreatest_spec (P := fun i => i^100 ≤ n) (Nat.zero_le n) (by simp)
  · by_contra! h
    have hi := Nat.le_findGreatest (P := fun i => i^100 ≤ n)
      ((Nat.le_self_pow (by decide : 100 ≠ 0) (base n+1)).trans h) h
    exact (Nat.not_succ_le_self _) hi

theorem upper (n : ℕ) (h : 512 ≤ base n) : n ≤ 2 * (base n)^100 := by
  let X : ℝ := base n
  have hx : 512 ≤ X := by unfold X; exact_mod_cast h
  have xp : 0 < X := by linarith
  have half : 100 * (1/X) ≤ (1:ℝ)/2 := by
    field_simp
    linarith
  have b : (1/X + 1)^100 ≤ 2 := by
    calc
      _ ≤ exp (1/X)^100 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
      _ = exp (100 * (1/X)) := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (1/2) := exp_le_exp.mpr half
      _ ≤ 1/(1-1/2) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have eq : (X+1)^100 ≤ 2*X^100 := by
    rw [show X+1 = (1/X+1)*X by field_simp; ring,mul_pow]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  refine (bracket n).2.le.trans ?_
  unfold X at eq
  exact_mod_cast eq

theorem child (X : ℕ) (hX : 512^2 ≤ X) :
    let Y := base (X^80)
    512 ≤ Y ∧ 2*Y ≤ X ∧ X ≤ Y^2 ∧ X^7 ≤ Y^10 ∧ Y^10 ≤ X^8 ∧ X^8 ≤ 2*Y^10 := by
  let Y := base (X^80)
  have x : 2 ≤ X := by omega
  have y : 512 ≤ Y := by
    have hp : 512^100 ≤ X^80 := by
      calc
        _ ≤ 512^160 := Nat.pow_le_pow_right (by decide) (by decide)
        _ = (512^2)^80 := by rw [← pow_mul]
        _ ≤ X^80 := Nat.pow_le_pow_left hX _
    exact Nat.le_findGreatest (P := fun i => i^100 ≤ X^80)
      ((Nat.le_self_pow (by decide : 100 ≠ 0) 512).trans hp) hp
  have le : Y^10 ≤ X^8 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    rw [← pow_mul,← pow_mul]
    exact (bracket (X^80)).1
  have ge : X^8 ≤ 2*Y^10 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul]
    exact (upper _ y).trans (Nat.mul_le_mul_right _ (by decide))
  have low : X^7 ≤ Y^10 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    exact (Nat.mul_le_mul_right _ x).trans (by rw [← pow_succ']; exact ge)
  have half : 2*Y ≤ X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    rw [mul_pow]
    have hx : 2^10 ≤ X^2 := by
      exact le_trans (by decide : 2^10 ≤ (512^2)^2) (Nat.pow_le_pow_left hX _)
    exact (Nat.mul_le_mul hx le).trans (by rw [← pow_add])
  have sq : X ≤ Y^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 5 ≤ 7)).trans low
  exact ⟨y,half,sq,low,le,ge⟩

open scoped Topology

set_option maxRecDepth 4096 in
theorem exponential : ∃ C : ℕ, ∀ X K n : ℕ, C ≤ K → X ≤ K^2 → n ≤ 2*X^100 →
    (n:ℝ)*X ≤ (2:ℝ)^K := by
  have hlim : Tendsto (fun k : ℕ => (k : ℝ)^202 / (2 : ℝ)^k)
      atTop (𝓝 0) := by
    apply tendsto_pow_const_div_const_pow_of_one_lt
    norm_num
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ)^202 / (2 : ℝ)^k < 1 / 2 :=
    hlim.eventually_lt_const (by norm_num)
  obtain ⟨C, hC⟩ := eventually_atTop.1 hev
  refine ⟨C, ?_⟩
  intro X K n hK hX hn
  have hnat : n * X ≤ 2 * K^202 := by
    calc
      n * X ≤ (2 * X^100) * X := Nat.mul_le_mul_right X hn
      _ = 2 * X^101 := by rw [mul_assoc, ← pow_succ]
      _ ≤ 2 * (K^2)^101 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX 101)
      _ = 2 * K^202 := by rw [← pow_mul]
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hdiv : (K : ℝ)^202 / (2 : ℝ)^K < 1 / 2 := hC K hK
  have hcross := (div_lt_div_iff₀ (pow_pos htwo K) htwo).mp hdiv
  calc
    (n : ℝ) * X ≤ 2 * (K : ℝ)^202 := by exact_mod_cast hnat
    _ ≤ (2 : ℝ)^K := by
      rw [mul_comm]
      simpa only [one_mul] using hcross.le


end PortScale
