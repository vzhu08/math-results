import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Polynomial Filter Topology
namespace NonnegativeControl.PosAux

variable {ι : Type} [Fintype ι]

def wave (a : ι → ℂ) (P : ι → ℂ[X]) (t : ℝ) : ℂ :=
  ∑ i, Complex.exp (a i * t) * (P i).eval (t : ℂ)

/-- Subtract the translate by h times exp(-zh). -/
private def shift (a : ι → ℂ) (P : ι → ℂ[X]) (z : ℂ) (h : ℝ) (i : ι) : ℂ[X] :=
  P i - C (Complex.exp ((a i - z) * h)) * taylor (h:ℂ) (P i)

private theorem wave_shift (a : ι → ℂ) (P : ι → ℂ[X]) (z : ℂ) (h t : ℝ) :
    wave a (shift a P z h) t =
      wave a P t - Complex.exp (-z * h) * wave a P (t+h) := by
  simp only [wave, shift, eval_sub, eval_mul, eval_C, taylor_eval, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_add]
  apply congrArg (fun v => wave a P t - v)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have he : a i * t + (a i - z) * h = -z * h + a i * ((t : ℂ) + h) := by ring
  rw [he]

omit [Fintype ι] in
private theorem shift_zero (a : ι → ℂ) {P : ι → ℂ[X]} {z : ℂ} {h : ℝ}
    {i : ι} (hi : P i = 0) : shift a P z h i = 0 := by simp [shift, hi]

omit [Fintype ι] in
private theorem shift_le (a : ι → ℂ) (P : ι → ℂ[X]) (z : ℂ) (h : ℝ) (i : ι) :
    (shift a P z h i).natDegree ≤ (P i).natDegree := by
  apply (natDegree_sub_le _ _).trans
  exact max_le le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_taylor _ _).le)

omit [Fintype ι] in
private theorem shift_coeff (a : ι → ℂ) (P : ι → ℂ[X]) (z : ℂ) (h : ℝ) (i : ι) :
    (shift a P z h i).coeff (P i).natDegree =
      (1 - Complex.exp ((a i - z) * h)) * (P i).leadingCoeff := by
  rw [shift, coeff_sub, coeff_C_mul, coeff_taylor_natDegree, sub_mul 1, one_mul]
  rfl

private def weight (P : ι → ℂ[X]) : ℕ :=
  ∑ i, if P i = 0 then 0 else (P i).natDegree + 1

private theorem weight_drop (a : ι → ℂ) {P : ι → ℂ[X]} {j : ι} (hj : P j ≠ 0) (h : ℝ) :
    weight (shift a P (a j) h) < weight P := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : P i = 0
    · rw [ite_eq_left (shift_zero a hi)]
      exact Nat.zero_le _
    · rw [ite_eq_right hi]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.add_le_add_right (shift_le _ _ _ _ _) _
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [ite_eq_right hj]
    split_ifs with hj'
    · exact Nat.succ_pos _
    · have hle := shift_le a P (a j) h j
      have hne : (shift a P (a j) h j).natDegree ≠ (P j).natDegree := by
        intro he
        apply leadingCoeff_ne_zero.mpr hj'
        rw [leadingCoeff, he, shift_coeff]
        simp
      omega

private theorem half_turn (u : ℂ) (hu : u.im ≠ 0) :
    ∃ h c : ℝ, 0 < h ∧ 0 < c ∧ Complex.exp (u * h) = -(c : ℂ) := by
  let h := Real.pi / |u.im|
  have hh : 0 < h := div_pos Real.pi_pos (abs_pos.mpr hu)
  have he : (u * h).im = Real.pi ∨ (u * h).im = -Real.pi := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
    rcases lt_or_gt_of_ne hu with hn | hp
    · right
      unfold h
      rw [abs_of_neg hn, div_neg, mul_neg, mul_div_cancel₀ _ hu]
    · left
      unfold h
      rw [abs_of_pos hp, mul_div_cancel₀ _ hu]
  refine ⟨h, Real.exp (u*h).re, hh, Real.exp_pos _, ?_⟩
  conv_lhs => rw [← Complex.re_add_im (u * h), Complex.exp_add]
  rw [Complex.ofReal_exp]
  rcases he with he | he
  · rw [he, Complex.exp_pi_mul_I, mul_neg_one]
  · rw [he, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp

private theorem separate (u : ℂ) (hu : u ≠ 0) :
    ∃ h : ℝ, 0 < h ∧ Complex.exp (u * h) ≠ 1 := by
  by_cases h : u.im = 0
  · have he : (u.re : ℂ) = u := by simpa [h] using Complex.re_add_im u
    refine ⟨1, one_pos, ?_⟩
    intro hc
    rw [Complex.ofReal_one, mul_one, ← he, ← Complex.ofReal_exp] at hc
    have hre : Real.exp u.re = 1 := Complex.ofReal_injective (by simpa using hc)
    exact hu (by rw [← he, show u.re = 0 from Real.exp_injective (hre.trans Real.exp_zero.symm), Complex.ofReal_zero])
  · obtain ⟨s,c,hs,hc,he⟩ := half_turn u h
    refine ⟨s,hs,?_⟩
    intro h1
    have hre := congrArg Complex.re (he.symm.trans h1)
    simp at hre
    linarith

private theorem positive_zero (a : ι → ℂ) (P : ι → ℂ[X])
    (hr : ∀ i, (a i).im = 0 → P i = 0)
    (hp : ∀ t : ℝ, 0 ≤ t → ∃ r : ℝ, 0 ≤ r ∧ wave a P t = r) :
    ∀ t : ℝ, 0 ≤ t → wave a P t = 0 := by
  induction hw : weight P using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases h0 : ∀ i, P i = 0
    · simp [wave, h0]
    push Not at h0
    obtain ⟨j,hj⟩ := h0
    have hn : (-a j).im ≠ 0 := by simpa using (mt (hr j) hj)
    obtain ⟨s,c,hs,hc,he⟩ := half_turn _ hn
    have hstep (t : ℝ) (ht : 0 ≤ t) : ∃ r : ℝ, 0 ≤ r ∧
        wave a (shift a P (a j) s) t = r ∧ ‖wave a P t‖ ≤ r := by
      obtain ⟨v,hv,hev⟩ := hp t ht
      obtain ⟨w,hv',hew⟩ := hp (t+s) (by linarith)
      refine ⟨v+c*w, by positivity, ?_, ?_⟩
      · rw [wave_shift, he, hev, hew, Complex.ofReal_add, Complex.ofReal_mul]
        ring
      · rw [hev, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
        exact le_add_of_nonneg_right (mul_nonneg hc.le hv')
    have hlt := (weight_drop a hj s).trans_eq hw
    have hi := ih _ hlt (shift a P (a j) s) (fun i h => shift_zero a (hr i h))
      (fun t ht => by obtain ⟨r,h₁,h₂,-⟩ := hstep t ht; exact ⟨r,h₁,h₂⟩) rfl
    intro t ht
    obtain ⟨r, -, he', hr'⟩ := hstep t ht
    rw [hi t ht, eq_comm, Complex.ofReal_eq_zero] at he'
    exact norm_le_zero_iff.mp (he' ▸ hr')

private theorem independent (a : ι → ℂ) (ha : Function.Injective a) (P : ι → ℂ[X])
    (he : ∀ t : ℝ, 0 ≤ t → wave a P t = 0) (i : ι) : P i = 0 := by
  classical
  induction hw : weight P using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases h0 : ∀ j, j ≠ i → P j = 0
    · apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : (Set.range (fun n : ℕ => (n : ℂ))).Infinite :=
        Set.infinite_range_of_injective Nat.cast_injective
      apply hinf.mono
      rintro _ ⟨k, rfl⟩
      have h := he k (by positivity)
      rw [wave, Finset.sum_eq_single i (fun j _ hji => by simp [h0 j hji])
        (by simp), Complex.ofReal_natCast] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
    push Not at h0
    obtain ⟨j,hji,hj⟩ := h0
    obtain ⟨s,hs,hne⟩ := separate (a i - a j) (sub_ne_zero.mpr (ha.ne hji.symm))
    have hlt := (weight_drop a hj s).trans_eq hw
    have hq := ih _ hlt (shift a P (a j) s)
      (fun t ht => by rw [wave_shift, he t ht, he (t+s) (by linarith), mul_zero, sub_zero]) rfl
    have h := shift_coeff a P (a j) s i
    rw [hq, coeff_zero, eq_comm] at h
    exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm))

theorem positive_unique (a : ι → ℂ) (ha : Function.Injective a) (P : ι → ℂ[X])
    (hr : ∀ i, (a i).im = 0 → P i = 0)
    (hp : ∀ t : ℝ, 0 ≤ t → ∃ r : ℝ, 0 ≤ r ∧ wave a P t = r) :
    ∀ i, P i = 0 :=
  independent a ha P (positive_zero a P hr hp)

end NonnegativeControl.PosAux
