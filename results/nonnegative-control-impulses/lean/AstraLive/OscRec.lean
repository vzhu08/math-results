import AstraLive.OscPerturb

namespace NonnegativeControl
open InnerProductGeometry

private lemma rotate_constant {x : ℕ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hx : ∀ i, stepSeq a x i = 0) (M : ℕ) (hne : ∀ i, i ≤ M → x i ≠ 0) :
    arcSum (rot a x) M = 0 := by
  have he (i) : rot a x (i+1) = rot a x i := by
    have h := sub_eq_zero.mp (hx i)
    unfold rot
    rw [h,pow_succ',mul_div_mul_left _ _ ha]
  apply Finset.sum_eq_zero
  intro i hi
  rw [he]
  exact angle_self (div_ne_zero (hne i (Finset.mem_range.mp hi).le) (pow_ne_zero _ ha))

private theorem arc_bound (L : List ℂ) (z : ℂ) {δ Ω : ℝ} (hd : 0 ≤ δ)
    (hs : (z::L).Pairwise (fun a b => a.im ≤ b.im))
    (hb : ∀ u ∈ z::L, |u.im| ≤ Ω)
    {x : ℕ → ℂ} {M : ℕ} (hne : ∀ i, i ≤ M → x i ≠ 0)
    (h : annih ((z::L).map fun a => Complex.exp (δ * a)) x) :
    arcSum (rot (Complex.exp (δ * z)) x) M ≤ L.length * Real.pi + M*δ*(Ω-z.im) := by
  induction L generalizing z x M with
  | nil =>
    have hz := (le_abs_self _).trans (hb z (by simp))
    rw [rotate_constant (Complex.exp_ne_zero _) (by simpa [annih] using h) M hne]
    simp only [List.length_nil,Nat.cast_zero,zero_mul,zero_add]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hz)
  | cons w L ih =>
    obtain ⟨hw,ht⟩ := List.pairwise_cons.mp hs
    have hwz := hw w (by simp)
    have hwΩ := (le_abs_self _).trans (hb w (by simp))
    let R := (L.length : ℝ)*Real.pi + ((M-1:ℕ):ℝ)*δ*(Ω-w.im)
    apply le_trans (b := Real.pi + R + M * |((δ:ℂ)*w).im-((δ:ℂ)*z).im|)
    · apply arc_reduce hne
      intro y hy he
      refine ih w ht (fun u hu => hb u (List.mem_cons_of_mem _ hu)) hy ?_
      simp only [List.map_cons, annih] at h ⊢
      rw [he]
      exact h
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hwz hd))]
      have hk : ((M-1:ℕ):ℝ)*δ*(Ω-w.im) ≤ M*δ*(Ω-w.im) := by
        gcongr
        exact Nat.sub_le _ _
      unfold R
      linarith

theorem flips_le {L : List ℂ} {δ Ω : ℝ} (hd : 0 ≤ δ)
    (hs : L.Pairwise (fun a b => a.im ≤ b.im))
    (hb : ∀ u ∈ L, |u.im| ≤ Ω)
    {x : ℕ → ℝ} {M : ℕ} (hne : ∀ i, i ≤ M → x i ≠ 0)
    (h : annih (L.map fun a => Complex.exp (δ * a)) (fun i => (x i : ℂ)))
    (ht : δ * Ω < Real.pi / 2) :
    (Real.pi - 2*δ*Ω) * (((Finset.range M).filter (fun i => x i * x (i+1) < 0)).card : ℝ) ≤
      (L.length - 1 : ℝ) * Real.pi + M * δ * Ω := by
  cases L with
  | nil =>
    simp only [List.map_nil, annih, Complex.ofReal_eq_zero] at h
    exact (hne 0 (by omega) (h 0)).elim
  | cons z L =>
    have hz : |((δ:ℂ)*z).im| = δ * |z.im| := by simp [Complex.mul_im, abs_mul, abs_of_nonneg hd]
    have hle := mul_le_mul_of_nonneg_left (hb z (by simp)) hd
    have hh := arc_bound L z hd hs hb
      (x := fun i => (x i : ℂ)) (M := M) (fun i hi => by simp [hne i hi]) h
    rw [arc_real hne (hz.trans_lt (hle.trans_lt ht)), hz] at hh
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hw := mul_le_mul_of_nonneg_left (neg_le_abs z.im) (show 0 ≤ (M:ℝ)*δ by positivity)
    have hcard : 0 ≤ (((Finset.range M).filter (fun i => x i * x (i+1) < 0)).card : ℝ) := by positivity
    generalize (((Finset.range M).filter (fun i => x i * x (i+1) < 0)).card : ℝ) = c at *
    linarith [mul_le_mul_of_nonneg_right hle hcard]

end NonnegativeControl
