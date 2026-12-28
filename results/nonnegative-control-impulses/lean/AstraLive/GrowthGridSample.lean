import AstraLive.OscGrid
import Mathlib.Analysis.Analytic.IsolatedZeros

open Filter Topology Set
namespace NonnegativeControl
namespace GrowthGridAux

private noncomputable def count (x : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => x i * x (i+1) < 0)).card

private theorem count_mono (x : ℕ → ℝ) : Monotone (count x) := by
  intro m n h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem count_lt {x : ℕ → ℝ} {M : ℕ} (hx : ∀ i, i ≤ M → x i ≠ 0)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) (hop : x a * x b < 0) :
    count x a < count x b := by
  induction b, hab using Nat.le_induction with
  | base => exact ((mul_self_nonneg _).not_gt hop).elim
  | succ i hai ih =>
    by_cases ht : x i * x (i+1) < 0
    · apply lt_of_le_of_lt (count_mono x hai)
      unfold count
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left ht,
        Finset.card_insert_of_notMem (by simp)]
      omega
    · apply lt_of_lt_of_le (ih (by omega) ?_) (count_mono x (Nat.le_succ _))
      by_contra! h
      have hpos := mul_nonneg h (not_lt.mp ht)
      have hneg := mul_neg_of_neg_of_pos hop (sq_pos_of_ne_zero (hx i (by omega)))
      exact hpos.not_gt (by convert hneg using 1; ring)

private theorem count_witnesses {x : ℕ → ℝ} {M : ℕ}
    (hx : ∀ i, i ≤ M → x i ≠ 0) (D : Finset ℝ) (j : ℝ → ℕ)
    (hd : ∀ t ∈ D, j t ≤ M ∧ x (j t) < 0)
    (hp : ∀ t ∈ D, ∀ u ∈ D, t < u → ∃ i, j t ≤ i ∧ i ≤ j u ∧ 0 < x i) :
    2 * D.card ≤ count x M + 2 := by
  let rank := fun t => count x (j t) / 2
  have hstrict : StrictMonoOn rank (D : Set ℝ) := by
    intro t ht u hu htu
    obtain ⟨i, hti, hiu, hi⟩ := hp t ht u hu htu
    have h₁ := count_lt hx hti (hiu.trans (hd u hu).1)
      (mul_neg_of_neg_of_pos (hd t ht).2 hi)
    have h₂ := count_lt hx hiu (hd u hu).1 (mul_neg_of_pos_of_neg hi (hd u hu).2)
    unfold rank
    omega
  have hm : MapsTo rank (D : Set ℝ) (Finset.range (count x M / 2 + 1) : Set ℕ) := by
    intro t ht
    apply Finset.mem_range.mpr
    have h := count_mono x (hd t ht).1
    unfold rank
    omega
  have hc := Finset.card_le_card_of_injOn rank hm hstrict.injOn
  rw [Finset.card_range] at hc
  omega

private noncomputable def idx (T : ℝ) (m : ℕ) (t : ℝ) := ⌊t / (T / m)⌋₊

private theorem sample {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t)
    {P : ℝ → Prop} (hp : ∀ᶠ u in 𝓝 t, P u) :
    ∀ᶠ m : ℕ in atTop, ∀ σ ∈ Ioo 0 (T / m), P ((idx T m t : ℝ) * (T / m) + σ) := by
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp hp
  have lim : Tendsto (fun m : ℕ => T / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [eventually_gt_atTop 0, lim.eventually (gt_mem_nhds he)] with m hm hδ
  intro σ hσ
  let δ := T / m
  have hd : 0 < δ := by unfold δ; positivity
  have hl : (idx T m t : ℝ) * δ ≤ t :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))
  have hu : t < ((idx T m t : ℝ) + 1) * δ :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  apply hε
  rw [Real.dist_eq, abs_lt]
  change δ < ε at hδ
  change 0 < σ ∧ σ < δ at hσ
  change -ε < (idx T m t : ℝ) * δ + σ - t ∧ (idx T m t : ℝ) * δ + σ - t < ε
  constructor <;> linarith

private theorem avoid {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hn : ∃ t, f t ≠ 0)
    (t : ℝ) : ∀ᶠ σ in 𝓝[>] (0 : ℝ), f (t + σ) ≠ 0 := by
  have hlim : Tendsto (fun σ => t + σ) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hι : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := t)).add hι
    · filter_upwards [eventually_mem_nhdsWithin] with σ hσ
      exact (lt_add_of_pos_right t (show 0 < σ from hσ)).ne'
  refine hlim.eventually (p := fun u => f u ≠ 0) ?_
  rcases (hf t (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨s, hs⟩ := hn
    have h0 : f = fun _ => 0 := hf.eq_of_eventuallyEq analyticOnNhd_const h
    exact (hs (congrFun h0 s)).elim
  · exact h

end GrowthGridAux
open GrowthGridAux

theorem GrowthGridAux.sample_flips (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ) (hn : ∃ t, f t ≠ 0)
    {T : ℝ} (hT : 0 < T) (D : Finset ℝ)
    (hd : ∀ t ∈ D, t ∈ Set.Icc 0 T ∧ f t < 0)
    (hp : ∀ t ∈ D, ∀ u ∈ D, t < u → ∃ s ∈ Set.Ioo t u, 0 < f s) :
    ∀ᶠ M : ℕ in Filter.atTop, ∃ σ ∈ Ioo 0 (T / M),
      let x := fun j : ℕ => f ((j:ℝ)*(T/M)+σ)
      (∀ i, i ≤ M → x i ≠ 0) ∧
      2 * D.card ≤ ((Finset.range M).filter (fun i => x i * x (i+1) < 0)).card + 2 := by
  have hc := continuousOn_univ.mp hf.continuousOn
  have neg : ∀ᶠ M : ℕ in atTop, ∀ t ∈ D, ∀ σ ∈ Ioo 0 (T/M),
      f ((idx T M t : ℝ) * (T/M) + σ) < 0 := by
    refine (eventually_all_finset D).mpr fun t ht => ?_
    exact sample hT (hd t ht).1.1 (hc.continuousAt.eventually (gt_mem_nhds (hd t ht).2))
  have pos : ∀ᶠ M : ℕ in atTop, ∀ t ∈ D, ∀ u ∈ D, t < u → ∀ σ ∈ Ioo 0 (T/M),
      ∃ s ∈ Ioo t u, 0 < f ((idx T M s : ℝ) * (T/M) + σ) := by
    refine (eventually_all_finset D).mpr fun t ht => (eventually_all_finset D).mpr fun u hu => ?_
    by_cases htu : t < u
    · obtain ⟨s, hs, hfs⟩ := hp t ht u hu htu
      have hpos := sample hT ((hd t ht).1.1.trans hs.1.le)
        (P := fun v => 0 < f v) (hc.continuousAt.eventually (lt_mem_nhds hfs))
      filter_upwards [hpos] with M hm
      exact fun _ σ hσ => ⟨s, hs, hm σ hσ⟩
    · exact Eventually.of_forall fun _ h => (htu h).elim
  filter_upwards [neg, pos, eventually_gt_atTop 0] with M hm hp' hM
  have hdlt : 0 < T / M := by positivity
  have he : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (M+1),
      f ((i:ℝ)*(T/M)+σ) ≠ 0 :=
    (eventually_all_finset _).mpr fun i _ => avoid hf hn _
  obtain ⟨σ, hσ, hgood⟩ := (he.and (show ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Ioo 0 (T/M)
    from Ioo_mem_nhdsGT hdlt)).exists
  have hx (i : ℕ) (hi : i ≤ M) := hσ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨σ, hgood, hx, count_witnesses hx D (idx T M) ?_ ?_⟩
  · intro t ht
    refine ⟨Nat.floor_le_of_le ((div_le_iff₀ hdlt).mpr ?_), hm t ht σ hgood⟩
    rw [mul_div_cancel₀ _ (by positivity : (M : ℝ) ≠ 0)]
    exact (hd t ht).1.2
  · intro t ht u hu htu
    obtain ⟨s, hs, hfs⟩ := hp' t ht u hu htu σ hgood
    have mono : Monotone (idx T M) :=
      fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right h hdlt.le)
    exact ⟨idx T M s, mono hs.1.le, mono hs.2.le, hfs⟩

end NonnegativeControl
