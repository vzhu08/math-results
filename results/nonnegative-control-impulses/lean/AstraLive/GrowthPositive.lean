import AstraLive.GrowthPositiveCompact

noncomputable section
open Polynomial
namespace NonnegativeControl
namespace PosAux

private theorem eval_coeffs {P : ℂ[X]} {n : ℕ} (h : P.natDegree ≤ n) (t : ℂ) :
    (∑ j : Fin (n+1), P.coeff j.val * t^j.val) = P.eval t := by
  have he := congrArg (Polynomial.eval t) (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h))
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at he
  exact (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * t^j) _).trans he.symm

private def translated (L : Finset ℂ) (n : ℕ) (P : ℂ → ℂ[X]) (x : ℝ)
    (i : ↥L) (j : Fin (n+1)) :=
  Complex.exp (i.val * x) * (taylor (x:ℂ) (P i.val)).coeff j.val

private theorem translated_sample (L : Finset ℂ) (n : ℕ) (P : ℂ → ℂ[X]) (x t : ℝ)
    (hd : ∀ z ∈ L, (P z).natDegree ≤ n) :
    sample (fun i : ↥L => i.val) (translated L n P x) t =
      ∑ z ∈ L, Complex.exp (z * (↑(x+t) : ℂ)) * (P z).eval (↑(x+t) : ℂ) := by
  rw [← Finset.sum_attach]
  unfold sample
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdegree : (taylor (x:ℂ) (P i.val)).natDegree ≤ n := by
    rw [natDegree_taylor]
    exact hd i.val i.property
  simp only [translated, mul_assoc, ← Finset.mul_sum]
  rw [eval_coeffs hdegree, taylor_eval, ← mul_assoc, ← Complex.exp_add, ← mul_add,
    Complex.ofReal_add, add_comm (t:ℂ) (x:ℂ)]

private theorem translated_norm (L : Finset ℂ) (n : ℕ) (P : ℂ → ℂ[X]) (x : ℝ)
    (i : ↥L) (j : Fin (n+1)) :
    ‖translated L n P x i j‖ =
      Real.exp (i.val.re * x) * ‖(taylor (x:ℂ) (P i.val)).coeff j.val‖ := by
  simp [translated, Complex.norm_exp, Complex.mul_re]

private theorem translated_le (L : Finset ℂ) (n : ℕ) (P : ℂ → ℂ[X]) (x : ℝ)
    (i : ↥L) (hi : i.val.im = 0) (j : Fin (n+1)) :
    ‖translated L n P x i j‖ ≤
      ∑ w ∈ L.filter (fun w => w.im = 0), Real.exp (w.re*x) *
        ∑ j ∈ Finset.range (n+1), ‖(taylor (x:ℂ) (P w)).coeff j‖ := by
  rw [translated_norm]
  refine le_trans ?_ (Finset.single_le_sum (f := fun w => Real.exp (w.re*x) *
    ∑ k ∈ Finset.range (n+1), ‖(taylor (x:ℂ) (P w)).coeff k‖)
      (fun w _ => by positivity) (Finset.mem_filter.mpr ⟨i.property, hi⟩))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr j.isLt)

end PosAux
open PosAux

theorem growth_positive (L : Finset ℂ) (n : ℕ) :
    ∃ H K : ℝ, 0 < H ∧ 0 < K ∧
    ∀ (P : ℂ → Polynomial ℂ), (∀ z ∈ L, (P z).natDegree ≤ n) →
    ∀ f : ℝ → ℝ, (∀ t : ℝ, (f t : ℂ) = ∑ z ∈ L, Complex.exp (z*t) * (P z).eval (t:ℂ)) →
    ∀ x : ℝ, (∀ s ∈ Set.Icc 0 H, 0 ≤ f (x+s)) →
    ∀ z ∈ L, Real.exp (z.re*x) * ‖(P z).eval (x:ℂ)‖ ≤
      K * ∑ w ∈ L.filter (fun w => w.im = 0), Real.exp (w.re*x) *
        ∑ j ∈ Finset.range (n+1), ‖(Polynomial.taylor (x:ℂ) (P w)).coeff j‖ := by
  obtain ⟨H, hH, hw⟩ := witness (fun i : ↥L => i.val) Subtype.val_injective n
  refine ⟨H, H, hH, hH, ?_⟩
  intro P hd f hf x hx z hz
  let c := translated L n P x
  have hg : Good (fun i : ↥L => i.val) c H := by
    intro t ht
    unfold c
    rw [translated_sample L n P x t hd, ← hf, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hx t ht, rfl⟩
  let i : ↥L := ⟨z,hz⟩
  have he : Real.exp (z.re*x) * ‖(P z).eval (x:ℂ)‖ = ‖c i 0‖ := by
    unfold c
    rw [translated_norm, Fin.val_zero, taylor_coeff_zero]
  rw [he]
  refine (norm_le_pi_norm (c i) 0).trans ((norm_le_pi_norm c i).trans ?_)
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, norm_zero]
    positivity
  · obtain ⟨u, hu, j, hle⟩ := hw c hc hg
    exact hle.trans (mul_le_mul_of_nonneg_left (translated_le L n P x u hu j) hH.le)

end NonnegativeControl
