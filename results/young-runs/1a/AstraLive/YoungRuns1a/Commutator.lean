import AstraLive.YoungRuns1a.DiagonalBound

namespace YoungRuns1a
noncomputable section

private theorem radius_neg (x : Point) : radius (-x) = radius x := by
  simp only [radius, Prod.fst_neg, Prod.snd_neg, norm_neg]

private theorem cap_bound (R m : ℕ) (x d : Point) :
    |cap R x ^ (m+1) - cap R (x+d) ^ (m+1)| ≤
      (2*radius d)^(m+1) * cap R (x+d)^m := by
  cases R with
  | zero =>
    have hz (y : Point) : cap 0 y = 0 := by simp [cap, (radius_pos y).le]
    simp only [hz, zero_pow (Nat.succ_ne_zero m), sub_self, abs_zero]
    have := radius_pos d
    positivity
  | succ R =>
    have hd := cap_lipschitz (R+1) x (x+d)
    rw [show x - (x+d) = -d by abel, radius_neg] at hd
    exact weight_difference (cap_nonneg _ _) (le_min (radius_one _) (by simp))
      (radius_one d) hd m

private def commTerm (A : Operator) (u : Lattice) (R m : ℕ) (d x : Point) : ℂ :=
  ↑(cap R x^(m+1)-cap R (x+d)^(m+1)) * entry A x (x+d) * u.val (x+d)

private theorem comm_sum (A : Operator) (u : Lattice) (R m : ℕ) (x : Point) :
    HasSum (fun d => commTerm A u R m d x)
      (((weight R ^ (m+1)) (A u) - A ((weight R ^ (m+1)) u)).val x) := by
  rw [lp.coeFn_sub, Pi.sub_apply, weight_pow]
  apply (((entry_sum A u x).mul_left ((cap R x : ℂ)^(m+1))).sub
    (entry_sum A ((weight R ^ (m+1)) u) x)).congr_fun
  intro d
  rw [commTerm, weight_pow]
  push_cast
  ring

private theorem comm_estimate (A : Operator) (u : Lattice) (R m : ℕ)
    (x d : Point) (C : ℝ) (hc : radius d^(m+1)*‖entry A x (x+d)‖ ≤ C) :
    ‖commTerm A u R m d x‖ ≤ (2^(m+1)*C) * ‖((weight R^m) u).val (x+d)‖ := by
  rw [commTerm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, weight_pow,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (cap_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cap_bound R m x d) (norm_nonneg _)) (norm_nonneg _)).trans ?_
  rw [mul_pow]
  have hn := cap_nonneg R (x+d)
  calc
    _ = (2^(m+1)*(radius d^(m+1)*‖entry A x (x+d)‖)) *
        (cap R (x+d)^m * ‖u.val (x+d)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
      (by positivity)

/-- Weighted commutator estimate by summing along displacements.
The constant is independent of the truncation radius. -/
theorem Localized.commutator {A : Operator} (hA : Localized A) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, ∀ u : Lattice,
      ‖(weight R ^ (m+1)) (A u) - A ((weight R ^ (m+1)) u)‖ ≤ C * ‖(weight R^m) u‖ := by
  obtain ⟨F,hf,hb⟩ := hA (m+1)
  have hn (d : Point) : 0 ≤ (2 : ℝ)^(m+1)*F d := by
    have h : 0 ≤ F d := le_trans (mul_nonneg (pow_nonneg (radius_pos d).le _) (norm_nonneg _))
      (hb 0 d)
    positivity
  refine ⟨∑' d, 2^(m+1)*F d, tsum_nonneg hn, fun R u => ?_⟩
  exact diagonal_bound (hf.mul_left _) hn
    (fun x d => comm_estimate A u R m x d _ (hb x d)) (comm_sum A u R m)

end
end YoungRuns1a
