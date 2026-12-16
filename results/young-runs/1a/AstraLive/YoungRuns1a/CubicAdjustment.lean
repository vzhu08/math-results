import AstraLive.YoungRuns1a.ProductExpansion

namespace YoungRuns1a
open Filter Set YoungRuns
open scoped Topology ContDiff
noncomputable section

def cubicLog (s : ℝ) := (s : ℂ)^3 * logValue s

theorem scaled_log : Tendsto (fun s : ℝ => (s:ℂ)*logValue s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [Polynomial.eval_X,logValue] using x_mul_log_poly_zero Polynomial.X

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem log_expansion {u : ℝ → E} {A : ℕ → E} (h : SingleExpansion u A 0) :
    SingleExpansion (fun s => logValue s • u s) 0 A := by
  intro n
  let r (s : ℝ) := u s - ∑ i ∈ Finset.range (n+1), (s:ℂ)^i • A i
  have he : Tendsto (fun s : ℝ => ‖r s‖ / s^(n+1)) (𝓝[>] (0:ℝ)) (𝓝 ‖A (n+1)‖) := by
    have ht := h (n+1)
    simp only [Pi.zero_apply,smul_zero,add_zero, Finset.sum_range_succ (n := n+1), ← sub_sub] at ht
    have hh : Tendsto (fun s : ℝ => ((s:ℂ)^(n+1))⁻¹ • r s) (𝓝[>] (0:ℝ)) (𝓝 (A (n+1))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
      have hp : 0 < s := hs
      have hn := pow_ne_zero (n+1) (Complex.ofReal_ne_zero.mpr hp.ne')
      change ‖r s - (s:ℂ)^(n+1) • A (n+1)‖ / s^(n+1) = _
      conv_rhs =>
        arg 1
        rhs
        rw [← inv_smul_smul₀ hn (A (n+1))]
      rw [← smul_sub,norm_smul,norm_inv,norm_pow,Complex.norm_real,
        Real.norm_of_nonneg hp.le,inv_mul_eq_div]
    apply hh.norm.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
    rw [norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (le_of_lt hs),
      inv_mul_eq_div]
  have ht := scaled_log.norm.mul he
  rw [norm_zero,zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
  have hp : 0 < s := hs
  simp only [Pi.zero_apply,zero_add,smul_comm ((s:ℂ)^_) (logValue s),← Finset.smul_sum,
    ← smul_sub,norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  unfold r
  rw [pow_succ]
  field_simp

theorem delayed_expansion {u : ℝ → E} {A : ℕ → E} (h : SingleExpansion u A 0) :
    SingleExpansion (fun s => cubicLog s • u s) 0
      (insertTerm 0 (insertTerm 0 (insertTerm 0 A))) := by
  have he : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (A 0)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa using h 0
  have h₁ : Tendsto (fun s : ℝ => s • logValue s • u s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_smul,Complex.coe_smul,zero_smul] using scaled_log.smul he
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h₂ := hid.smul h₁
  have h₃ := hid.smul h₂
  simp only [zero_smul,id_eq] at h₂ h₃
  have h₀ : insertTerm (0:E) 0 = 0 := by funext n; cases n <;> rfl
  have hh := (log_expansion h).shift h₁ 0
  simp only [zero_add,h₀] at hh
  have ht := hh.shift h₂ 0
  simp only [zero_add,h₀] at ht
  have hv := ht.shift h₃ 0
  simp only [zero_add,h₀] at hv
  apply hv.congr
  apply Eventually.of_forall
  intro s
  simp only [cubicLog,pow_succ,pow_zero,one_mul,mul_smul,Complex.coe_smul]

theorem RegularPart.cubic {u : ℝ → Lattice} (h : RegularPart u) :
    ∃ B : ℕ → rapidSpace, SingleExpansion (fun s => cubicLog s • u s) 0
      (fun n => (B n).val) ∧ (∀ i, i < 3 → B i = 0) ∧ (B 3).val = u 0 := by
  obtain ⟨A,he,ha⟩ := h.expansion
  let B := insertTerm 0 (insertTerm 0 (insertTerm 0 A))
  have hb : (fun n => (B n).val) = insertTerm 0 (insertTerm 0 (insertTerm 0
      (fun n => (A n).val))) := by
    funext n
    rcases n with _|_|_|n <;> rfl
  refine ⟨B,by rw [hb]; exact delayed_expansion he,?_,ha⟩
  intro i hi
  interval_cases i <;> rfl

end
end YoungRuns1a
