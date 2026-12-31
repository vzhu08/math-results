import AstraLive.Basic

namespace AstraLive
open Finset

variable {n : ℕ} {h R : ℝ} {c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

theorem lastMass (n : ℕ) (c : ℕ → ℝ) :
    mass n c (last n) = c n := by
  simp [mass, last, mul_ite]

theorem lastTrace (n : ℕ) (h : ℝ) : Trace n h (last n) (last n) := by
  refine ⟨rfl, fun i hi => ?_⟩
  simp [last, ne_of_lt hi]

theorem geoTrace (n : ℕ) (h : ℝ) :
    Trace n h (fun i => (1-h)^i) (fun _ => 1) := by
  refine ⟨by simp, fun i _ => ?_⟩
  dsimp
  rw [pow_succ]
  ring

theorem quadTest (d : Data n h R c w) :
    (1 - mass n c (fun i => (1-h)^i))^2 + R * (1-h)^(2*n) = 1 := by
  have e := d.polar _ _ _ _ 1 1 (geoTrace n h) (geoTrace n h)
  simp only [sub_self, mul_zero, add_zero, sum_const_zero, mul_one] at e
  rw [mul_comm 2 n, pow_mul]
  linear_combination e

private theorem lastRows (n : ℕ) (w : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j *
      ((g i - g j) * last n i)) =
    ∑ j ∈ range n, w n j * (g n - g j) := by
  rw [sum_range_succ]
  have z : (∑ i ∈ range n, ∑ j ∈ range (n+1), w i j *
      ((g i - g j) * last n i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [last, ne_of_lt (mem_range.mp hi)]
  rw [z, zero_add, sum_range_succ]
  simp [last]

theorem terminalDiag (d : Data n h R c w) :
    (c n)^2 = R + 2 * weight n n w := by
  have e := d.polar _ _ _ _ 0 0 (lastTrace n h) (lastTrace n h)
  have l : last n n = 1 := by simp [last]
  have E : (∑ j ∈ range n, w n j * (last n n - last n j)) = weight n n w := by
    apply sum_congr rfl
    intro j hj
    simp [last, ne_of_lt (mem_range.mp hj)]
  simp only [sub_zero, lastMass, zero_mul, add_zero, mul_add, sum_add_distrib,
    lastRows, E] at e
  rw [l] at e
  linear_combination e

theorem terminalGeo (d : Data n h R c w) :
    c n * (1 - mass n c (fun i => (1-h)^i)) =
      ∑ j ∈ range n, w n j * ((1-h)^j - (1-h)^n) := by
  have e := d.polar _ _ _ _ 1 0 (geoTrace n h) (lastTrace n h)
  have l : last n n = 1 := by simp [last]
  simp only [sub_self, mul_zero, add_zero, sub_zero, lastMass, l, lastRows n w (fun i => (1-h)^i),
    mul_one, one_mul, zero_mul] at e
  have a : (∑ j ∈ range n, w n j * ((1-h)^j - (1-h)^n)) =
      -(∑ j ∈ range n, w n j * ((1-h)^n - (1-h)^j)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [a]
  linear_combination -e

theorem endLe (d : Data n h R c w) : c n ≤ R := by
  rw [← d.total]
  simp only [mass, mul_one]
  exact single_le_sum (f := c) (fun i _ => d.cp i) (mem_range.mpr (Nat.lt_succ_self n))

theorem smallTerminal (d : Data n h R c w) (hh : 1 ≤ h) (hu : h < 2)
    (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ n) :
    |c n * (1 - mass n c (fun i => (1-h)^i))| ≤
      2 * weight n k w + 2 * weight n n w * (h-1)^k := by
  rw [terminalGeo d]
  have h0 : 0 ≤ h-1 := by linarith
  have h1 : h-1 ≤ 1 := by linarith
  have hr : |1-h| = h-1 := by rw [abs_of_nonpos (by linarith : 1-h ≤ 0)]; ring
  have maj : ∀ j, j < n →
      |w n j * ((1-h)^j - (1-h)^n)| ≤
      2 * (if j < k then w n j else 0) + 2 * w n j * (h-1)^k := by
    intro j hj
    rw [abs_mul, abs_of_nonneg (d.wp n j)]
    have norm := abs_sub ((1-h)^j) ((1-h)^n)
    rw [abs_pow, abs_pow, hr] at norm
    by_cases hjk : j < k
    · rw [if_pos hjk]
      have u : |(1-h)^j - (1-h)^n| ≤ 2 := by
        linarith [pow_le_one₀ h0 h1 (n := j), pow_le_one₀ h0 h1 (n := n)]
      nlinarith [mul_le_mul_of_nonneg_left u (d.wp n j),
        mul_nonneg (d.wp n j) (pow_nonneg h0 k)]
    · rw [if_neg hjk]
      have u : |(1-h)^j - (1-h)^n| ≤ 2 * (h-1)^k := by
        linarith [pow_le_pow_of_le_one h0 h1 (le_of_not_gt hjk),
          pow_le_pow_of_le_one h0 h1 hk]
      linarith [mul_le_mul_of_nonneg_left u (d.wp n j)]
  have s : (∑ j ∈ range n, if j < k then w n j else 0) = weight n k w := by
    rw [← sum_filter]
    have eq : (range n).filter (fun i => i < k) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      exact ⟨And.right, fun hi => ⟨lt_of_lt_of_le hi hk, hi⟩⟩
    rw [eq]
    rfl
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j hj => maj j (mem_range.mp hj))).trans
  rw [sum_add_distrib, ← mul_sum, s, ← sum_mul, ← mul_sum]
  exact le_rfl

end AstraLive
