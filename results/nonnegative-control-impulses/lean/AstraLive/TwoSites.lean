import AstraLive.Deficit

namespace NonnegativeControl
open MeasureTheory

theorem two_sites {d : ℕ} (hd : d = 0) (β : Option (Fin d) → ℝ) (hβ : β none = 1)
    (N : ℕ) (hn : N = 1) :
    let T := horizon N
    let x := start β T
    ∃ s t : ℝ, s ∈ Set.Ioo 0 T ∧ t ∈ Set.Ioo 0 T ∧ s ≠ t ∧
      (∃ a b' : ℝ, 0 < a ∧ 0 < b' ∧
        reach β x T (ENNReal.ofReal a • Measure.dirac s) ∧
        reach β x T (ENNReal.ofReal b' • Measure.dirac t)) ∧
      ∀ p : State d →ₗ[ℝ] ℝ, p (col β s) = 0 → p (col β t) = 0 := by
  subst d N
  intro T x
  let u := fun k : Fin (1+1) => (1-rho) * Real.exp (site k)
  have pos (k) : 0 < u k := mul_pos gap_pos (Real.exp_pos _)
  have val (k) : u k * Real.exp (-site k) = 1 - rho := by
    rw [show u k = (1-rho) * Real.exp (site k) from rfl, mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have same (k) : u k • col β (site k) = deficit β T := by
    apply Prod.ext
    · rw [Prod.smul_fst, smul_eq_mul, col_fst, deficit_fst, val]
    · funext j
      cases j with
      | none =>
        rw [Prod.smul_snd, Pi.smul_apply, Complex.real_smul, col_snd, hβ, one_mul, phase_site,
          ← mul_assoc, ← Complex.ofReal_mul, val, deficit_none β hβ]
      | some j => exact Fin.elim0 j
  have reaches (k) : reach β x T (ENNReal.ofReal (u k) • Measure.dirac (site k)) := by
    have ht : 0 < T := lt_trans (by norm_num) (horizon_ge 1)
    refine ⟨ht.le, ⟨by simp [smul_apply]⟩, ?_, ?_⟩
    · have hmem : site k ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self (site_in k)
      rw [smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), smul_zero]
    · rw [integral_smul_measure, ENNReal.toReal_ofReal (pos k).le, integral_dirac, same]
      exact sub_eq_iff_eq_add'.mp rfl
  refine ⟨site (0 : Fin (1+1)), site (1 : Fin (1+1)), site_in _, site_in _,
    site_inj.ne (by decide), ⟨u 0, u 1, pos 0, pos 1, reaches 0, reaches 1⟩, ?_⟩
  intro p hp
  have he := congrArg p ((same 1).trans (same 0).symm)
  rw [map_smul, map_smul, hp, smul_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (pos 1).ne'

end NonnegativeControl
