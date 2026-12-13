import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from the integer bound to the source's logarithmic liminf.
Every smaller exponent is an eventual lower bound. -/

open Filter
namespace Spine

theorem exponent_of_bound (f : ℕ → ℕ)
    (hu : ∀ n, f n ≤ n)
    (hl : ∀ n, 129 ≤ n → n ^ 13 ≤ 129 ^ 13 * (f n) ^ 20) :
    (13 : ℝ) / 20 ≤ liminf (fun n : ℕ => Real.log (f n) / Real.log n) atTop := by
  have estimates (n : ℕ) (hn : 129 ≤ n) :
      0 < Real.log n ∧ Real.log (f n) ≤ Real.log n ∧
        13 * Real.log n ≤ 13 * Real.log 129 + 20 * Real.log (f n) := by
    have hn1 : (1 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le (by decide : (1 : ℕ) < 129) hn)
    have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
    have hp : (n : ℝ) ^ 13 ≤ (129 : ℝ) ^ 13 * (f n : ℝ) ^ 20 := by
      exact_mod_cast hl n hn
    have hfne : (f n : ℝ) ≠ 0 := by
      intro hz
      have hpos := lt_of_lt_of_le (pow_pos hn0 13) hp
      simp [hz] at hpos
    have hf0 : (0 : ℝ) < f n :=
      lt_of_le_of_ne (Nat.cast_nonneg _) hfne.symm
    have hfn : (f n : ℝ) ≤ n := by exact_mod_cast hu n
    refine ⟨Real.log_pos hn1, Real.log_le_log hf0 hfn, ?_⟩
    have h := Real.log_le_log (pow_pos hn0 13) hp
    have h129 : (129 : ℝ) ^ 13 ≠ 0 := by positivity
    rw [Real.log_mul h129 (pow_ne_zero 20 hfne)] at h
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  let S : Set ℝ :=
    {a | ∀ᶠ n : ℕ in atTop, a ≤ Real.log (f n) / Real.log n}
  have hS : BddAbove S := by
    refine ⟨1, ?_⟩
    intro a ha
    change ∀ᶠ n : ℕ in atTop, a ≤ Real.log (f n) / Real.log n at ha
    obtain ⟨n, hna, hn⟩ := (ha.and (eventually_ge_atTop (129 : ℕ))).exists
    obtain ⟨hpos, hle, _⟩ := estimates n hn
    exact hna.trans ((div_le_iff₀ hpos).2 (by simpa only [one_mul] using hle))
  change (13 : ℝ) / 20 ≤ sSup S
  apply le_of_not_gt
  intro h
  obtain ⟨a, hsup, ha⟩ := exists_between h
  apply (not_le_of_gt hsup)
  apply le_csSup hS
  change ∀ᶠ n : ℕ in atTop, a ≤ Real.log (f n) / Real.log n
  have hd : 0 < 13 - 20 * a := by linarith only [ha]
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (129 : ℕ),
    ht.eventually (eventually_ge_atTop (13 * Real.log 129 / (13 - 20 * a)))]
    with n hn hcut
  obtain ⟨hpos, _, hlow⟩ := estimates n hn
  have hmul : 13 * Real.log 129 ≤ Real.log n * (13 - 20 * a) :=
    (div_le_iff₀ hd).mp hcut
  apply (le_div_iff₀ hpos).2
  nlinarith only [hmul, hlow]

end Spine
