import AstraLive.Bounds

open ContinuousLinearMap
namespace SmallRows

variable {K R X : Type*} [RCLike K]
  [NormedAddCommGroup R] [NormedSpace K R]
  [NormedAddCommGroup X] [NormedSpace K X]

theorem graph_extension (T : R →ₗ[K] X) (w : X →L[K] K) (M : ℝ)
    (hm : 0 ≤ M) (hb : ∀ a, ‖w (T a)‖ ≤ M * max ‖T a‖ ‖a‖) :
    ∃ h : X →L[K] K, ‖h‖ ≤ M ∧ ∀ a, ‖(w - h) (T a)‖ ≤ M * ‖a‖ := by
  let G : Submodule K (X × R) :=
    LinearMap.range (T.prod (LinearMap.id : R →ₗ[K] R))
  let f : G →L[K] K :=
    (w.comp (ContinuousLinearMap.fst K X R)).comp G.subtypeL
  have hf : ‖f‖ ≤ M := by
    apply f.opNorm_le_bound hm
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hy
    exact hb a
  have hext : ∃ F : (X × R) →L[K] K,
      (∀ y : G, F y = f y) ∧ ‖F‖ = ‖f‖ := by
    apply exists_extension_norm_eq
  obtain ⟨F, hF, hn⟩ := hext
  have eval_le (x : X) (a : R) : ‖F (x, a)‖ ≤ M * max ‖x‖ ‖a‖ :=
    (F.le_opNorm (x, a)).trans
      (mul_le_mul_of_nonneg_right (hn.le.trans hf) (norm_nonneg (x, a)))
  let h : X →L[K] K := F.comp (ContinuousLinearMap.inl K X R)
  refine ⟨h, h.opNorm_le_bound hm ?_, ?_⟩
  · intro x
    change ‖F (x, (0 : R))‖ ≤ M * ‖x‖
    simpa only [norm_zero, max_eq_left (norm_nonneg x)] using eval_le x 0
  · intro a
    have hg : F (T a, a) = w (T a) :=
      hF ⟨(T a, a), LinearMap.mem_range.mpr ⟨a, rfl⟩⟩
    change ‖w (T a) - F (T a, (0 : R))‖ ≤ M * ‖a‖
    rw [← hg, ← map_sub]
    change ‖F (T a - T a, a - 0)‖ ≤ M * ‖a‖
    rw [sub_self, sub_zero]
    simpa only [norm_zero, max_eq_right (norm_nonneg a)] using eval_le 0 a

theorem missing_row {T : R →ₗ[K] X} {w : X →L[K] K} {b : ℝ}
    (hb : 0 ≤ b) (h : ¬ Witness T w b) :
    ∃ u, Domain T u ∧ ‖w - u‖ ≤ b := by
  unfold Witness at h
  push Not at h
  obtain ⟨t,ht,h⟩ := h
  let c : K := ↑t
  have hc : ‖c‖ = t := by simp only [c, RCLike.norm_ofReal, abs_of_pos ht]
  let U : R →ₗ[K] X := c • T
  have hU : ∀ a, ‖U a‖ ≤ 1 → ‖a‖ ≤ 1 → ‖w (U a)‖ ≤ b := by
    intro a ha hx
    have eq : U a = T (c • a) := by rw [map_smul]; rfl
    rw [eq] at ha ⊢
    apply h _ ha
    rw [norm_smul,hc]
    exact mul_le_of_le_one_right ht.le hx
  obtain ⟨g,hg,hres⟩ := graph_extension U w b hb (scale_bound U w b hU)
  refine ⟨w - g, ⟨b / t, div_nonneg hb ht.le, ?_⟩, ?_⟩
  · intro a
    have ha := hres a
    change ‖(w - g) (c • T a)‖ ≤ b * ‖a‖ at ha
    rw [map_smul, norm_smul, hc] at ha
    rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm _ t]
    exact ha
  · rwa [sub_sub_cancel]

theorem threshold_iff (T : R →ₗ[K] X) (w : X →L[K] K) (d : ℝ) :
    (∀ u, Domain T u → d ≤ ‖w - u‖) ↔
      ∀ b : ℝ, 0 ≤ b → b < d → Witness T w b := by
  constructor
  · intro hd b hb hlt
    by_contra h
    obtain ⟨u, hu, he⟩ := missing_row hb h
    exact (not_le.mpr hlt) ((hd u hu).trans he)
  · intro h u hu
    by_contra! he
    obtain ⟨b,hb,hbd⟩ := exists_between he
    exact (not_le.mpr hb) (upper (h b ((norm_nonneg _).trans hb.le) hbd) u hu)

theorem positive_iff (T : R →ₗ[K] X) (w : X →L[K] K) :
    (∃ d : ℝ, 0 < d ∧ ∀ u, Domain T u → d ≤ ‖w - u‖) ↔
      ∃ b : ℝ, 0 < b ∧ Witness T w b := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨b,hb,hbd⟩ := exists_between hd
    exact ⟨b,hb,(threshold_iff T w d).mp h b hb.le hbd⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,upper h⟩

end SmallRows
