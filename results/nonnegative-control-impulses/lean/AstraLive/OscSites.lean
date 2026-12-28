import AstraLive.OscBase
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace NonnegativeControl
open Filter Set Topology

/-- A nontrivial analytic function is nonzero immediately to the right of any point. -/
private lemma isolated_right {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ t, f t ≠ 0) (x : ℝ) : ∀ᶠ s in 𝓝[>] x, f s ≠ 0 := by
  rcases (hf x (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨t, ht⟩ := hn
    exact (ht (congrFun (hf.eq_of_eventuallyEq analyticOnNhd_const h) t)).elim
  · exact h.filter_mono (nhdsGT_le_nhdsNE x)

private lemma choose_shift {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ t, f t ≠ 0) {T U : ℝ} (hu : T < U) (hp : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Icc 0 T ∧ f t = 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ D, t+τ < U ∧ f (t+τ) ≠ 0 ∧ (t < T → 0 < f (t+τ)) := by
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  refine (hpos.and ?_).exists
  refine (eventually_all_finset D).mpr fun t ht => ?_
  have ht0 := (hd t ht).1
  have hlim : Tendsto (fun τ : ℝ => t+τ) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hpos.mono fun τ hτ => show t < t + τ from lt_add_of_pos_right t hτ⟩
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Ioi 0))).const_add t)
  have hbetween : ∀ᶠ s in 𝓝[>] t, s < U ∧ f s ≠ 0 ∧ (t < T → 0 < f s) := by
    refine ((eventually_lt_nhds (ht0.2.trans_lt hu)).filter_mono nhdsWithin_le_nhds).and ?_
    refine (isolated_right hf hn t).and ?_
    by_cases hlt : t < T
    · have hgt : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
      filter_upwards [hgt, (eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds,
        isolated_right hf hn t] with s hts hs hs'
      exact fun _ => lt_of_le_of_ne (hp s ⟨ht0.1.trans hts.le, hs.le⟩) hs'.symm
    · exact Eventually.of_forall fun _ h => (hlt h).elim
  exact hlim.eventually hbetween

private lemma positive_between {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ t, f t ≠ 0) {T : ℝ} (hp : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ T) (htu : t < u) :
    ∃ s ∈ Ioo t u, 0 < f s := by
  have hgt : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
  obtain ⟨s, hne, hts, hsu⟩ := ((isolated_right hf hn t).and
    (hgt.and ((eventually_lt_nhds htu).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨s, ⟨hts, hsu⟩, lt_of_le_of_ne (hp s ⟨ht.trans hts.le, hsu.le.trans hu⟩) hne.symm⟩

theorem negative_sites (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hn : ∃ t, f t ≠ 0) {T U : ℝ} (hT : 0 < T) (hu : T < U)
    (hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (D : Finset ℝ)
    (hd : ∀ t ∈ D, t ∈ Set.Icc 0 T ∧ f t = 0) :
    ∃ ε τ : ℝ, ∃ H : Finset ℝ, let g := fun t => f t - ε * f (t+τ)
      (∃ t, g t ≠ 0) ∧ H.card = D.card ∧
      (∀ t ∈ H, t ∈ Set.Icc 0 U ∧ g t < 0) ∧
      (∀ t ∈ H, ∀ u ∈ H, t < u → ∃ s ∈ Set.Ioo t u, 0 < g s) := by
  obtain ⟨τ, hτ, hshift⟩ := choose_shift hf hn hu hp D hd
  -- The only site that can move is the right endpoint, and it moves to the right.
  let v := fun t => if f (t+τ) < 0 then t+τ else t
  have hle (t : ℝ) : t ≤ v t := by
    unfold v
    split
    · exact le_add_of_nonneg_right hτ.le
    · exact le_rfl
  have hfix (t : ℝ) (ht : t ∈ D) (hlt : t < T) : v t = t :=
    ite_eq_right (not_lt.mpr ((hshift t ht).2.2 hlt).le)
  have hmono : StrictMonoOn v (D : Set ℝ) := by
    intro t ht u hu htu
    rw [hfix t ht (htu.trans_le (hd u hu).1.2)]
    exact htu.trans_le (hle u)
  let g := fun (ε t : ℝ) => f t - ε * f (t+τ)
  have hlim (s : ℝ) : Tendsto (fun ε => g ε s) (𝓝[>] 0) (𝓝 (f s)) := by
    have h : Continuous (fun ε => g ε s) := continuous_const.sub (continuous_id.mul continuous_const)
    simpa [g] using ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hnz : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ t, g ε t ≠ 0 := by
    obtain ⟨s, _, hs⟩ := positive_between hf hn hp le_rfl le_rfl hT
    exact ((hlim s).eventually_const_lt hs).mono fun ε he => ⟨s, he.ne'⟩
  have hneg : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ D, v t ∈ Icc 0 U ∧ g ε (v t) < 0 := by
    refine (eventually_all_finset D).mpr fun t ht => ?_
    have htv : v t ∈ Icc 0 U := by
      refine ⟨(hd t ht).1.1.trans (hle t), ?_⟩
      unfold v
      split
      · exact (hshift t ht).1.le
      · exact (hd t ht).1.2.trans hu.le
    refine (Eventually.of_forall fun _ => htv).and ?_
    by_cases hlt : f (t+τ) < 0
    · have hh : f (v t) < 0 := by simpa only [v, ite_eq_left hlt]
      exact (hlim (v t)).eventually_lt_const hh
    · have he : v t = t := ite_eq_right hlt
      have hpos : 0 < f (t+τ) := lt_of_le_of_ne (not_lt.mp hlt) (hshift t ht).2.1.symm
      have hep : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
      refine hep.mono fun ε he' => ?_
      rw [he]
      unfold g
      rw [(hd t ht).2, zero_sub]
      exact neg_neg_of_pos (mul_pos he' hpos)
  have hsep : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ D, ∀ u ∈ D, t < u →
      ∃ s ∈ Ioo (v t) (v u), 0 < g ε s := by
    refine (eventually_all_finset D).mpr fun t ht =>
      (eventually_all_finset D).mpr fun u hu => ?_
    by_cases htu : t < u
    · obtain ⟨s, hs, hfs⟩ := positive_between hf hn hp (hd t ht).1.1 (hd u hu).1.2 htu
      rw [hfix t ht (htu.trans_le (hd u hu).1.2)]
      exact ((hlim s).eventually_const_lt hfs).mono fun ε he _ =>
        ⟨s, ⟨hs.1, hs.2.trans_le (hle u)⟩, he⟩
    · exact Eventually.of_forall fun _ h => (htu h).elim
  obtain ⟨ε, he, he', he''⟩ := (hnz.and (hneg.and hsep)).exists
  refine ⟨ε, τ, D.image v, he, Finset.card_image_iff.mpr hmono.injOn, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact he' x hx
  · intro t ht u hu htu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    exact he'' x hx y hy ((hmono.lt_iff_lt hx hy).mp htu)

end NonnegativeControl
