import AstraLive.Endpoint
import AstraLive.Cut

namespace AstraLive
open Finset

theorem shortSteps {n : ℕ} {h R : ℝ} {c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (d : Data n h R c w) (hn : 1 ≤ n) (hh : 0 < h) (hu : h < 1) : False := by
  let q := fun i : ℕ => (1-h)^i
  have hr : 0 < 1-h := sub_pos.mpr hu
  have hqq := quadTest d
  have hm : mass n c q < 2 := by
    have hpos := mul_pos d.ratepos (pow_pos hr (2*n))
    change (1 - mass n c q)^2 + R * (1-h)^(2*n) = 1 at hqq
    nlinarith only [hqq, hpos, sq_nonneg (mass n c q - 2)]
  have hcm : c 0 < 2 := by
    apply lt_of_le_of_lt _ hm
    have u : c 0 * q 0 ≤ mass n c q :=
      single_le_sum (f := fun i => c i * q i)
        (fun i _ => mul_nonneg (d.cp i) (pow_nonneg hr.le i))
        (show 0 ∈ range (n+1) by simp)
    simpa [q] using u
  have p := d.polar _ _ _ _ 1 1 (CutAux.pathTrace n 1 h) (CutAux.pathTrace n 1 h)
  have hc : mass n c (cut 1) = c 0 := by simp [mass, cut, Nat.lt_one_iff, mul_ite]
  let b : ℕ → ℝ := fun i => if i = 0 then 0 else w i 0
  have bpos (i : ℕ) : 0 ≤ b i := by
    unfold b
    split
    · exact le_rfl
    · exact d.wp i 0
  have edge (i : ℕ) :
      (∑ j ∈ range (n+1), w i j *
         ((cut 1 i - cut 1 j) * (CutAux.path h 1 i - 1) +
          (cut 1 i - cut 1 j) * (CutAux.path h 1 i - 1))) =
       2 * (1-h) * b i := by
    by_cases hi : i = 0
    · subst i
      simp [CutAux.path, cut, b]
    have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    rw [Finset.sum_eq_single_of_mem 0 (show 0 ∈ range (n+1) by simp)]
    · rw [CutAux.pathAt h hi']
      simp [cut, b, hi, Nat.lt_one_iff] <;> ring
    · intro j _ hj
      simp [cut, Nat.lt_one_iff, hi, hj]
  simp only [hc, CutAux.cutAt hn, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
    edge, ← mul_sum] at p
  have z : c 0 = 0 := by
    have hb : 0 ≤ 2 * (1-h) * ∑ i ∈ range (n+1), b i :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => bpos i)
    nlinarith only [p, hb, hcm, d.cp 0]
  rw [z] at p
  have bz : (∑ i ∈ range (n+1), b i) = 0 := by
    apply (mul_eq_zero.mp (show 2 * (1-h) * (∑ i ∈ range (n+1), b i) = 0 by
      linarith only [p])).resolve_left
    positivity
  have hw := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ range (n+1)) => bpos i)).mp bz
  have hw0 : (∑ i ∈ range (n+1), (i : ℝ) * w i 0) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    by_cases hi0 : i = 0
    · simp [hi0]
    have wi : w i 0 = 0 := by simpa [b, hi0] using hw i hi
    rw [wi, mul_zero]
  have hc1 := cutOne d hn
  rw [z, hw0] at hc1
  linarith only [hc1, mul_pos d.ratepos hh]

theorem largeSteps {n : ℕ} {h R : ℝ} {c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (d : Data n h R c w) (hn : 1 ≤ n) (hh : 2 ≤ h) : False := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hR : 1 < R := by nlinarith only [hn', hh, d.rate]
  have hsq : (1:ℝ) ≤ (1-h)^2 := by nlinarith only [hh, sq_nonneg (h-2)]
  have hp : (1:ℝ) ≤ (1-h)^(2*n) := by
    rw [pow_mul]
    exact one_le_pow₀ hsq
  have hmul : 1 < R * (1-h)^(2*n) :=
    hR.trans_le (le_mul_of_one_le_right d.ratepos.le hp)
  linarith only [quadTest d, hmul, sq_nonneg (1 - mass n c (fun i => (1-h)^i))]

end AstraLive
