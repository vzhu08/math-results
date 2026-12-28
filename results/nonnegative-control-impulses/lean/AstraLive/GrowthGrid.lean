import AstraLive.GrowthSteps
import AstraLive.GrowthGridSample
import AstraLive.OscRec
import AstraLive.OscSites
import Mathlib.Analysis.Analytic.Constructions

namespace NonnegativeControl
open Filter Set Topology

private lemma arc_partial (L : List ℂ) (z b : ℂ) {δ R : ℝ} (hd : 0 ≤ δ)
    (hs : (z :: L ++ [b]).Pairwise (fun a b => a.im ≤ b.im))
    {x : ℕ → ℂ} {M : ℕ} (hne : ∀ i, i ≤ M → x i ≠ 0)
    (h : let y := steps ((z :: L).map fun a => Complex.exp (δ*a)) x
         (∀ i, i ≤ M-(z :: L).length → y i ≠ 0) ∧
           arcSum (rot (Complex.exp (δ*b)) y) (M-(z :: L).length) ≤ R) :
    arcSum (rot (Complex.exp (δ*z)) x) M ≤
      ((L.length : ℝ)+1) * Real.pi + M*δ*(b.im-z.im) + R := by
  induction L generalizing z x M with
  | nil =>
    have hzb : z.im ≤ b.im := (List.pairwise_cons.mp hs).1 b (by simp)
    simp only [List.map_cons, List.map_nil, steps, List.length_cons, List.length_nil,
      Nat.zero_add] at h
    have ht := arc_step (z := δ*z) (w := δ*b) hne (fun i hi => h.1 i (by omega))
    simp only [Complex.im_ofReal_mul, List.length_nil, Nat.cast_zero,
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hzb hd))] at ht ⊢
    linarith [h.2]
  | cons w L ih =>
    obtain ⟨hw, ht⟩ := List.pairwise_cons.mp hs
    have hwz : z.im ≤ w.im := hw w (by simp)
    have hwb : w.im ≤ b.im := (List.pairwise_cons.mp ht).1 b (by simp)
    let S := ((L.length : ℝ)+1) * Real.pi + ((M-1:ℕ):ℝ)*δ*(b.im-w.im) + R
    apply le_trans (b := Real.pi + S + M * |((δ:ℂ)*w).im-((δ:ℂ)*z).im|)
    · apply arc_reduce hne
      intro y hy he
      refine ih w ht hy ?_
      simp only [List.map_cons, steps, List.length_cons, he] at h ⊢
      rw [show M - 1 - (L.length+1) = M - (L.length+1+1) by omega]
      exact h
    · simp only [Complex.im_ofReal_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hwz hd))]
      have hle : ((M-1:ℕ):ℝ)*δ*(b.im-w.im) ≤ M*δ*(b.im-w.im) := by
        gcongr
        exact Nat.sub_le _ _
      unfold S
      linarith

private lemma flips_partial {L : List ℂ} {b : ℂ} {δ R : ℝ} (hd : 0 ≤ δ)
    (hs : (L ++ [b]).Pairwise (fun a b => a.im ≤ b.im))
    (hb : 0 ≤ b.im) {x : ℕ → ℝ} {M : ℕ} (hne : ∀ i, i ≤ M → x i ≠ 0)
    (h : let y := steps (L.map fun a => Complex.exp (δ*a)) (fun i => (x i : ℂ))
         (∀ i, i ≤ M-L.length → y i ≠ 0) ∧
           arcSum (rot (Complex.exp (δ*b)) y) (M-L.length) ≤ R)
    (ht : δ * |(L.headD b).im| < Real.pi / 2) :
    (Real.pi - 2*δ*|(L.headD b).im|) *
      (((Finset.range M).filter (fun i => x i * x (i+1) < 0)).card : ℝ) ≤
      (L.length : ℝ) * Real.pi + M*δ*b.im + R := by
  have hz : |((δ:ℂ)*(L.headD b)).im| = δ * |(L.headD b).im| := by
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hd]
  have harc := arc_real hne (hz.trans_lt ht)
  rw [hz] at harc
  cases L with
  | nil =>
    simp only [List.headD, List.length_nil, Nat.cast_zero, List.map_nil, steps,
      Nat.sub_zero, abs_of_nonneg hb] at harc h ⊢
    linarith [h.2, show 0 ≤ (M:ℝ)*δ*b.im by positivity]
  | cons z L =>
    have hle := arc_partial L z b hd hs (x := fun i => (x i : ℂ)) (M := M)
      (fun i hi => by simp [hne i hi]) h
    simp only [List.headD, List.length_cons, Nat.cast_add, Nat.cast_one] at harc ⊢
    have hw := mul_le_mul_of_nonneg_left (neg_le_abs z.im) (show 0 ≤ (M:ℝ)*δ by positivity)
    linarith

private lemma rise_between {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ t, f t ≠ 0) {T : ℝ} (hp : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ T) (htu : t < u) :
    ∃ s ∈ Ioo t u, 0 < f s := by
  by_contra! h
  obtain ⟨x, htx, hxu⟩ := exists_between htu
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds htx hxu] with s hs
    exact le_antisymm (h s hs) (hp s ⟨ht.trans hs.1.le, hs.2.le.trans hu⟩)
  obtain ⟨a, ha⟩ := hn
  exact ha (congrFun (hf.eq_of_eventuallyEq analyticOnNhd_const he) a)

private lemma choose_level {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ t, f t ≠ 0) {T : ℝ} (hT : 0 < T) (hp : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Icc 0 T ∧ f t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, let g := fun t => f t - ε
      (∃ t, g t ≠ 0) ∧ (∀ t ∈ D, t ∈ Icc 0 T ∧ g t < 0) ∧
      (∀ t ∈ D, ∀ u ∈ D, t < u → ∃ s ∈ Ioo t u, 0 < g s) := by
  obtain ⟨a, -, ha⟩ := rise_between hf hn hp le_rfl le_rfl hT
  have hsep : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t ∈ D, ∀ u ∈ D, t < u →
      ∃ s ∈ Ioo t u, 0 < f s - ε := by
    refine (eventually_all_finset D).mpr fun t ht =>
      (eventually_all_finset D).mpr fun u hu => ?_
    by_cases htu : t < u
    · obtain ⟨s, hs, hfs⟩ := rise_between hf hn hp (hd t ht).1.1 (hd u hu).1.2 htu
      exact ((eventually_lt_nhds hfs).filter_mono nhdsWithin_le_nhds).mono
        fun _ he _ => ⟨s, hs, sub_pos.mpr he⟩
    · exact Eventually.of_forall fun _ h => (htu h).elim
  filter_upwards [hsep, (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with ε hsep' hε hpos
  refine ⟨⟨a, (sub_pos.mpr hε).ne'⟩, fun t ht => ⟨(hd t ht).1, ?_⟩, hsep'⟩
  exact sub_neg.mpr ((hd t ht).2.trans_lt hpos)

theorem grid_partial {L : List ℂ} {b : ℂ} {T R : ℝ} (hT : 0 < T)
    (hs : (L ++ [b]).Pairwise (fun a b => a.im ≤ b.im)) (hb : 0 ≤ b.im)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hn : ∃ t, f t ≠ 0)
    (hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (D : Finset ℝ)
    (hd : ∀ t ∈ D, t ∈ Set.Icc 0 T ∧ f t = 0)
    (ha : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, ∀ σ ∈ Set.Ioo 0 (T/M),
      let δ := T/M
      let y := steps (L.map fun a => Complex.exp (δ*a))
        (fun j => ((f ((j:ℝ)*δ+σ) - ε : ℝ) : ℂ))
      (∀ i, i ≤ M-L.length → y i ≠ 0) ∧
        arcSum (rot (Complex.exp (δ*b)) y) (M-L.length) ≤ R) :
    Real.pi*(2*(D.card:ℝ)-2) ≤ (L.length:ℝ)*Real.pi + T*b.im + R := by
  obtain ⟨ε, hε, hg, hneg, hsep⟩ := (ha.and (choose_level hf hn hT hp D hd)).exists
  let g := fun t => f t - ε
  have han : AnalyticOnNhd ℝ g univ := fun t ht => (hf t ht).sub analyticAt_const
  have hw := GrowthGridAux.sample_flips g han hg hT D hneg hsep
  let Ω := |(L.headD b).im|
  have ht : Tendsto (fun M : ℕ => T / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ M : ℕ in atTop, T / M * Ω < Real.pi / 2 :=
    (ht.mul_const Ω).eventually_lt_const (by rw [zero_mul]; positivity)
  have hlim : Tendsto (fun M : ℕ => (Real.pi - 2*(T/M)*Ω) * (2*(D.card:ℝ)-2)) atTop
      (𝓝 (Real.pi * (2*(D.card:ℝ)-2))) := by
    simpa using (tendsto_const_nhds (x := Real.pi) |>.sub ((ht.const_mul 2).mul_const Ω)
      |>.mul_const (2*(D.card:ℝ)-2))
  apply le_of_tendsto hlim
  filter_upwards [hsmall, hw, hε, eventually_gt_atTop 0] with M hM hw' hε' hm
  obtain ⟨σ, hσ, hx, hc⟩ := hw'
  let x := fun i : ℕ => g ((i:ℝ)*(T/M)+σ)
  have h := flips_partial (x := x) (δ := T/M) (by positivity) hs hb hx (hε' σ hσ) hM
  rw [mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ Real.pi - 2*(T/M)*Ω)) h
  rw [sub_le_iff_le_add]
  exact_mod_cast hc

end NonnegativeControl
