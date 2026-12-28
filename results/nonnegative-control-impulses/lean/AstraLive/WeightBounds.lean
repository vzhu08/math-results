import AstraLive.WeightPositive

open ComplexConjugate Filter Topology
noncomputable section
namespace NonnegativeControl.WAux

variable {d n : ℕ}

private theorem three_sites {z : Fin 1 → ℂ}
    (hz : ∀ j, z j = (-3 + 4 * Complex.I) / 5)
    (b : Fin 1 → ℂ) (hb : ∀ j, ‖b j‖ < 1/4) : strict z b 3 := by
  let x := (b 0).re
  let y := (b 0).im
  let w : Fin 3 → ℝ := ![(5 + 11*x + 2*y)/16, (3 - 3*x + 4*y)/8, (5 - 5*x - 10*y)/16]
  have hx : |x| < 1/4 := (Complex.abs_re_le_norm _).trans_lt (hb 0)
  have hy : |y| < 1/4 := (Complex.abs_im_le_norm _).trans_lt (hb 0)
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  refine ⟨w, ?_, moment_eq.mpr ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i <;> norm_num [w] <;> linarith
  · rw [Fin.sum_univ_three]
    norm_num [w]
    ring
  · intro j
    rw [Fin.eq_zero j, hz, value, Fin.sum_univ_three]
    apply Complex.ext <;>
      norm_num [w, x, y, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem threshold {z : Fin d → ℂ} (hz : Circle z) :
    ∃ K₀ : ℕ, 0 < K₀ ∧
      ((d = 1 ∧ ∀ j, z j = (-3 + 4 * Complex.I) / 5) → K₀ ≤ 100) ∧
      ∀ K : ℕ, K₀ ≤ K → ∀ N : ℕ, 2*d ≤ N → ∀ b : Fin d → ℂ,
        (∀ j, ‖b j‖ ≤ 2 / (K : ℝ)) → strict z b (N+1) := by
  by_cases h : d = 1 ∧ ∀ j, z j = (-3 + 4 * Complex.I) / 5
  · obtain ⟨rfl, hz₁⟩ := h
    refine ⟨100, by decide, fun _ => le_rfl, ?_⟩
    intro K hK N hN b hb
    refine extend hz (ε := 1/4) (three_sites hz₁) hN b ?_
    have hk : 100 ≤ (K : ℝ) := by exact_mod_cast hK
    intro j
    exact (hb j).trans_lt ((div_lt_iff₀ (by linarith : (0:ℝ) < K)).mpr (by linarith))
  · obtain ⟨ε, he, hs⟩ := radius hz
    obtain ⟨k, hk⟩ := exists_nat_gt (2/ε)
    have hkpos : 0 < k := by exact_mod_cast ((by positivity : 0 < 2/ε).trans hk)
    refine ⟨k, hkpos, fun h' => (h h').elim, ?_⟩
    intro K hK N hN b hb
    refine extend hz hs hN b ?_
    have hKpos : (0:ℝ) < K := by exact_mod_cast hkpos.trans_le hK
    have hlt : 2/ε < (K : ℝ) := hk.trans_le (by exact_mod_cast hK)
    intro j
    apply (hb j).trans_lt
    rw [div_lt_iff₀ hKpos, mul_comm]
    exact (div_lt_iff₀ he).mp hlt

theorem moment_bound {K : ℕ} (hK : 0 < K) {u : ℝ} (hu : (K : ℝ) ≤ u) (T : ℝ) :
    let ρ := 3 - 2 * Real.sqrt 2
    let phase := fun (v : ℝ) => Complex.exp (v * Complex.I)
    ‖(1 - ρ * phase (u * T)) * phase (-u * Real.pi / 4) /
        ((1 - (ρ : ℂ)) * (1 - u * Complex.I))‖ ≤ 2 / (K : ℝ) := by
  intro ρ phase
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hr : 0 < ρ ∧ ρ < 1 / 3 := by
    unfold ρ
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg 2
    constructor <;> nlinarith
  have hc : 0 < 1 - ρ := by linarith [hr.2]
  have hphase (v : ℝ) : ‖phase v‖ = 1 := Complex.norm_exp_ofReal_mul_I v
  have hn : ‖1 - (ρ : ℂ) * phase (u * T)‖ ≤ 1 + ρ := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1]
  have hd : (K : ℝ) ≤ ‖1 - u * Complex.I‖ := by
    apply hu.trans
    apply le_trans _ (Complex.abs_im_le_norm _)
    simp [abs_of_pos (hK'.trans_le hu)]
  rw [norm_div, norm_mul, hphase, mul_one, norm_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  apply (div_le_div_iff₀ (mul_pos hc (hK'.trans_le hd)) hK').mpr
  calc
    _ ≤ (1+ρ) * K := mul_le_mul_of_nonneg_right hn hK'.le
    _ ≤ (2 * (1-ρ)) * K := mul_le_mul_of_nonneg_right (by linarith [hr.2]) hK'.le
    _ ≤ _ := by rw [mul_assoc]; gcongr

end NonnegativeControl.WAux
