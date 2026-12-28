import AstraLive.Deficit
import AstraLive.Measures

noncomputable section
namespace NonnegativeControl
open MeasureTheory

variable {N d : ℕ} (K : ℕ) (α : Fin d → ℝ)
def rhs (T : ℝ) (j : Fin d) :=
  (1 - rho * phase (freq K α (some j) * T)) *
    phase (-freq K α (some j) * Real.pi / 4) /
    ((1 - (rho : ℂ)) * (1 - freq K α (some j) * Complex.I))

def face (N : ℕ) := {w : Fin (N+1) → ℝ |
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j, (∑ i, (w i : ℂ) * phase (2 * Real.pi * α j) ^ i.val) = rhs K α (horizon N) j}

private theorem coef (T : ℝ) (j) :
    (deficit (freq K α) T).2 (some j) = ((1-rho:ℝ) : ℂ) *
      phase (freq K α (some j) * Real.pi / 4) * rhs K α T j := by
  rw [deficit_snd, rhs, neg_mul, neg_div, phase_neg, Complex.ofReal_sub,Complex.ofReal_one]
  have hz : (1:ℂ) - rho ≠ 0 := by exact_mod_cast gap_pos.ne'
  have hq := phase_ne (freq K α (some j) * Real.pi / 4)
  rw [← div_div, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  field_simp

private theorem first (w : Fin (N+1) → ℝ) :
    (∑ i, mass i w • col (freq K α) (site i)).1 = (1-rho) * ∑ i, w i := by
  rw [Prod.fst_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_fst, smul_eq_mul, col_fst,mass,Real.exp_neg]
  field_simp

private theorem coord (w : Fin (N+1) → ℝ) (j) :
    (∑ i, mass i w • col (freq K α) (site i)).2 j =
      ((1-rho:ℝ) : ℂ) * ∑ i, (w i : ℂ) * phase (freq K α j * site i) := by
  rw [Prod.snd_sum,Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_snd, Pi.smul_apply, Complex.real_smul, col_snd,mass,Real.exp_neg,
    Complex.ofReal_mul,Complex.ofReal_inv]
  have he : (Real.exp (site i) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  field_simp

theorem endpoint (w : Fin (N+1) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    reach (freq K α) (start (freq K α) (horizon N)) (horizon N) (atoms w) ↔
      w ∈ face K α N := by
  let β := freq K α
  have hl : 0 ≤ horizon N := by linarith [horizon_ge N]
  unfold reach
  rw [and_iff_right hl,and_iff_right (atoms_finite w),and_iff_right (atoms_sites w),
    atoms_integral hw, ← sub_eq_iff_eq_add']
  change (deficit β (horizon N) = _) ↔ _
  have hn : ((1-rho:ℝ) : ℂ) ≠ 0 := by exact_mod_cast gap_pos.ne'
  have hs (j) : (∑ i, mass i w • col β (site i)).2 (some j) =
      ((1-rho:ℝ) : ℂ) * phase (β (some j) * Real.pi / 4) *
        ∑ i, (w i : ℂ) * phase (2 * Real.pi * α j) ^ i.val := by
    rw [coord, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show freq K α (some j) = K + α j from rfl,phase_extra]
    dsimp [β,freq]
    ring
  constructor
  · intro h
    refine ⟨hw,?_,?_⟩
    · have hf := congrArg Prod.fst h
      rw [first, deficit_fst] at hf
      exact (mul_left_cancel₀ gap_pos.ne' (hf.symm.trans (mul_one _).symm))
    intro j
    have hg := congrArg (fun v : State d => v.2 (some j)) h
    rw [hs,coef] at hg
    exact (mul_left_cancel₀ (mul_ne_zero hn (phase_ne _)) hg).symm
  rintro ⟨_,ht,hm⟩
  apply Prod.ext
  · rw [first, deficit_fst,ht,mul_one]
  funext j
  cases j with
  | some j => rw [hs,hm,coef]
  | none =>
    rw [deficit_none β rfl,coord]
    simp only [freq,Option.elim,one_mul,phase_site,← Finset.sum_mul,← Complex.ofReal_sum,
      ht,Complex.ofReal_one]

end NonnegativeControl
