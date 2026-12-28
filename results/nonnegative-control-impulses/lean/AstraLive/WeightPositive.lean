import AstraLive.WeightRank

open ComplexConjugate Filter Topology
noncomputable section
namespace NonnegativeControl.WAux

variable {d n : ℕ}

private def join (w v : Fin n → ℝ) := pad w + shift v

private theorem value_join (w v : Fin n → ℝ) (u : ℂ) :
    value (join w v) u = value w u + value v u * u := by
  rw [← value_pad w, ← value_shift v]
  simp [join, value, add_mul, Finset.sum_add_distrib]

private theorem value_scale (w : Fin n → ℝ) (r : ℝ) (u : ℂ) :
    value (r • w) u = (r : ℂ) * value w u := by
  simp [value, mul_assoc, Finset.mul_sum]

private theorem join_pos {w v : Fin (n+1) → ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) :
    ∀ i, 0 < join w v i := by
  have hnn (i) : 0 ≤ shift v i := by
    cases i using Fin.cases with
    | zero => simp [shift]
    | succ j => simpa [shift] using (hv j).le
  intro i
  change 0 < pad w i + shift v i
  cases i using Fin.lastCases with
  | last =>
    rw [show pad w (Fin.last _) = 0 by simp [pad], zero_add, ← Fin.succ_last]
    simpa [shift] using hv (Fin.last _)
  | cast j =>
    exact add_pos_of_pos_of_nonneg (by simpa [pad] using hw j) (hnn _)

private theorem quadratic (u : ℂ) (h : ‖u‖ = 1) :
    1 - 2 * (u.re : ℂ) * u + u^2 = 0 := by
  have hm := Complex.mul_conj u
  rw [Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one] at hm
  have ha := Complex.add_conj u
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at ha
  rw [← ha]
  linear_combination -hm

private theorem raw_zero {z : Fin d → ℂ} (hz : Circle z) :
    ∃ w : Fin (2*d+1) → ℝ, (∀ i, 0 < w i) ∧ ∀ j, value w (z j) = 0 := by
  induction d with
  | zero => exact ⟨fun _ => 1, fun _ => one_pos, fun j => Fin.elim0 j⟩
  | succ d ih =>
    have ht : Circle (fun i : Fin d => z i.succ) :=
      ⟨fun _ _ h => Fin.succ_injective d (hz.inj h), fun _ => hz.neg _,
        fun _ => hz.pos _, fun _ => hz.unit _⟩
    obtain ⟨w, hw, hv⟩ := ih ht
    let v := (-(z 0).re) • w
    have hp (i) : 0 < v i := smul_pos (neg_pos.mpr (hz.neg 0)) (hw i)
    rw [Nat.mul_succ]
    refine ⟨join (join w v) (join v w), join_pos (join_pos hw hp) (join_pos hp hw), ?_⟩
    intro j
    simp only [value_join, v, value_scale]
    cases j using Fin.cases with
    | zero =>
      rw [Complex.ofReal_neg]
      linear_combination value w (z 0) * (quadratic (z 0) (hz.unit 0))
    | succ j => simp [hv j]

private theorem strict_zero {z : Fin d → ℂ} (hz : Circle z) :
    strict z 0 (2*d+1) := by
  obtain ⟨w, hw, hv⟩ := raw_zero hz
  let c := ∑ i, w i
  have hc : 0 < c := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  refine ⟨c⁻¹ • w, fun i => smul_pos (inv_pos.mpr hc) (hw i), moment_eq.mpr ⟨?_, ?_⟩⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hc.ne'
  · intro j
    rw [value_scale, hv j, mul_zero]
    rfl

theorem radius {z : Fin d → ℂ} (hz : Circle z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : Fin d → ℂ, (∀ j, ‖b j‖ < ε) → strict z b (2*d+1) := by
  let f := LinearEquiv.ofBijective _ (square hz)
  have hcont : Continuous f.symm := f.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨w, hw, hm⟩ := strict_zero hz
  have h0 : f.symm (1,0) = w := by
    apply f.injective
    rw [f.apply_symm_apply]
    exact hm.symm
  have he : ∀ᶠ b : Fin d → ℂ in 𝓝 0, ∀ i, 0 < f.symm (1,b) i := by
    refine eventually_all.mpr fun i => ?_
    have hi : Continuous (fun b : Fin d → ℂ => f.symm (1,b) i) :=
      (continuous_apply i).comp (hcont.comp (continuous_const.prodMk continuous_id))
    exact hi.continuousAt.eventually (lt_mem_nhds (by simpa [h0] using hw i))
  obtain ⟨ε, hε, hr⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε, hε, fun b hb => ⟨f.symm (1,b), hr ?_, f.apply_symm_apply (1,b)⟩⟩
  rw [dist_zero_right]
  exact (pi_norm_lt_iff hε).mpr hb

theorem extend {z : Fin d → ℂ} (hz : Circle z) {ε : ℝ}
    (hs : ∀ b : Fin d → ℂ, (∀ j, ‖b j‖ < ε) → strict z b (2*d+1))
    {N : ℕ} (hn : 2*d ≤ N) (b : Fin d → ℂ) (hb : ∀ j, ‖b j‖ < ε) :
    strict z b (N+1) := by
  induction N, hn using Nat.le_induction generalizing b with
  | base => exact hs b hb
  | succ m _ ih =>
    obtain ⟨w, hw, hm⟩ := ih b hb
    obtain ⟨v, hv, hn⟩ := ih (fun j => b j / z j)
      (fun j => by simpa [norm_div, hz.unit] using hb j)
    obtain ⟨hws, hwv⟩ := moment_eq.mp hm
    obtain ⟨hvs, hvv⟩ := moment_eq.mp hn
    refine ⟨(1/2 : ℝ) • join w v, fun i => smul_pos (show 0 < (1/2 : ℝ) by norm_num) (join_pos hw hv i),
      moment_eq.mpr ⟨?_, ?_⟩⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, join, Pi.add_apply,
        Finset.sum_add_distrib, sum_pad, sum_shift, hws, hvs]
      norm_num
    · intro j
      have hne : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz.unit]; exact one_ne_zero)
      rw [value_scale, value_join, hwv, hvv, div_mul_cancel₀ _ hne]
      push_cast
      ring

end NonnegativeControl.WAux
