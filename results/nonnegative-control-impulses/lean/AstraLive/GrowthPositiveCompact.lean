import AstraLive.GrowthPositiveShift
noncomputable section
open Polynomial Filter Topology
namespace NonnegativeControl.PosAux
variable {ι : Type} [Fintype ι] {n : ℕ}

def sample (a : ι → ℂ) (c : ι → Fin (n+1) → ℂ) (t : ℝ) : ℂ :=
  ∑ i, Complex.exp (a i * t) * ∑ j, c i j * (t : ℂ)^j.val

private def poly (c : Fin (n+1) → ℂ) : ℂ[X] := ∑ j, C (c j) * X^j.val

private theorem zero_coeff {c : Fin (n+1) → ℂ} (h : poly c = 0) : c = 0 := by
  funext j
  have he := congrArg (fun p : ℂ[X] => p.coeff j.val) h
  simpa [poly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using he

private theorem sample_eq (a : ι → ℂ) (c : ι → Fin (n+1) → ℂ) (t : ℝ) :
    sample a c t = wave a (fun i => poly (c i)) t := by
  simp [wave, poly, sample, eval_finsetSum]

private theorem sample_cont (a : ι → ℂ) (t : ℝ) :
    Continuous (fun c : ι → Fin (n+1) → ℂ => sample a c t) := by
  unfold sample
  fun_prop

private theorem sample_scale (a : ι → ℂ) (c : ι → Fin (n+1) → ℂ) (t r : ℝ) :
    sample a (r • c) t = (r : ℂ) * sample a c t := by
  simp only [sample, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def Good (a : ι → ℂ) (c : ι → Fin (n+1) → ℂ) (H : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 H, 0 ≤ (sample a c t).re ∧ (sample a c t).im = 0

private theorem limit_unique (a : ι → ℂ) (ha : Function.Injective a)
    (c : ι → Fin (n+1) → ℂ) (hr : ∀ i, (a i).im = 0 → c i = 0)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ (sample a c t).re ∧ (sample a c t).im = 0) : c = 0 := by
  have h' (t : ℝ) (ht : 0 ≤ t) : ∃ r : ℝ, 0 ≤ r ∧ wave a (fun i => poly (c i)) t = r := by
    refine ⟨(sample a c t).re, (h t ht).1, ?_⟩
    rw [← sample_eq]
    simpa [(h t ht).2] using (Complex.re_add_im (sample a c t)).symm
  have hz (i) (hi : (a i).im = 0) : poly (c i) = 0 := by simp [hr i hi, poly]
  exact funext fun i => zero_coeff (positive_unique a ha _ hz h' i)

private theorem normalized (a : ι → ℂ) (ha : Function.Injective a) (n : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ c : ι → Fin (n+1) → ℂ, ‖c‖ = 1 → Good a c H →
      ∃ i, (a i).im = 0 ∧ ∃ j, 1 ≤ H * ‖c i j‖ := by
  by_contra! h
  let R : ℕ → ℝ := fun m => (m:ℝ) + 1
  have hr (m) : 0 < R m := by unfold R; positivity
  choose C hn hg hc using fun m => h (R m) (hr m)
  have hs (m) : C m ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hn]
  obtain ⟨c, hnorm, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  rw [Metric.mem_sphere, dist_zero_right] at hnorm
  have hR : Tendsto (R ∘ φ) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have hreal (i) (hi : (a i).im = 0) : c i = 0 := by
    funext j
    have hu := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j).norm
    apply norm_le_zero_iff.mp
    exact le_of_tendsto_of_tendsto hu (hR.const_div_atTop 1)
      (Eventually.of_forall fun m => ((lt_div_iff₀' (hr (φ m))).mpr (hc (φ m) i hi j)).le)
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (sample a c t).re ∧ (sample a c t).im = 0 := by
    have hsample := ((sample_cont a t).tendsto c).comp hlim
    have hgood : ∀ᶠ m in atTop, 0 ≤ (sample a (C (φ m)) t).re ∧
        (sample a (C (φ m)) t).im = 0 :=
      (hR.eventually (eventually_ge_atTop t)).mono fun m hm => hg _ t ⟨ht, hm⟩
    refine ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsample)
      (hgood.mono fun _ hh => hh.1), ?_⟩
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hsample)
      (tendsto_const_nhds.congr' (hgood.mono fun _ hh => hh.2.symm))
  rw [limit_unique a ha c hreal hp, norm_zero] at hnorm
  exact zero_ne_one hnorm

theorem witness (a : ι → ℂ) (ha : Function.Injective a) (n : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ c : ι → Fin (n+1) → ℂ, c ≠ 0 → Good a c H →
      ∃ i, (a i).im = 0 ∧ ∃ j, ‖c‖ ≤ H * ‖c i j‖ := by
  obtain ⟨H, hH, hw⟩ := normalized a ha n
  refine ⟨H, hH, ?_⟩
  intro c hc hg
  have hn := norm_pos_iff.mpr hc
  have hn' : ‖‖c‖⁻¹ • c‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hg' : Good a (‖c‖⁻¹ • c) H := by
    intro t ht
    obtain ⟨hre, him⟩ := hg t ht
    rw [sample_scale]
    simp [Complex.mul_re, Complex.mul_im, him, mul_nonneg (inv_nonneg.mpr hn.le) hre]
  obtain ⟨i, hi, j, hj⟩ := hw _ hn' hg'
  refine ⟨i, hi, j, ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    mul_left_comm H, ← div_eq_inv_mul] at hj
  simpa using (le_div_iff₀ hn).mp hj

end NonnegativeControl.PosAux
