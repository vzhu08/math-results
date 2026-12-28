import AstraLive.Atoms
import AstraLive.Concentration
import AstraLive.Analytic
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary
namespace Uniq

variable {c T : ℝ} {q b B : ℕ → ℝ} {S : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

lemma atomic_ext {μ ν : Measure ℝ} {Z : Set ℝ} (hZ : Z.Countable)
    (hμ : μ Zᶜ = 0) (hν : ν Zᶜ = 0)
    (h : ∀ s ∈ Z, μ {s} = ν {s}) : μ = ν := by
  ext E hE
  have hmass (ρ : Measure ℝ) (hρ : ρ Zᶜ = 0) :
      ρ E = ∑' x : ↥(E ∩ Z), ρ {x.val} := by
    have hh : ∀ᵐ x ∂ρ, x ∈ Z := ae_iff.mpr hρ
    have ha : E =ᵐ[ρ] E ∩ Z := by
      filter_upwards [hh] with x hx
      exact (show x ∈ E ↔ x ∈ E ∩ Z from ⟨fun he => ⟨he,hx⟩,fun he => he.1⟩)
    rw [measure_congr ha]
    have hc : (E ∩ Z).Countable := hZ.mono inter_subset_right
    have hd : (E ∩ Z).PairwiseDisjoint (fun x => ({x} : Set ℝ)) :=
      fun _ _ _ _ hxy => disjoint_singleton.mpr hxy
    simpa only [Set.biUnion_of_singleton] using
      measure_biUnion (μ := ρ) hc hd (fun x _ => measurableSet_singleton x)
  rw [hmass μ hμ, hmass ν hν]
  exact tsum_congr fun x => h x x.property.2

lemma differing {μ ν : Measure ℝ} {Q : ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ Q (Ioi 0)) (hn : ∃ s, 0 < s ∧ Q s ≠ 0)
    (hμ : μ {s | s ∈ Ioc 0 T ∧ Q s = 0}ᶜ = 0)
    (hν : ν {s | s ∈ Ioc 0 T ∧ Q s = 0}ᶜ = 0) (hne : μ ≠ ν) :
    ∃ s, s ∈ Ioc 0 T ∧ μ {s} ≠ ν {s} := by
  let Z := {s | s ∈ Ioc 0 T ∧ Q s = 0}
  have hc : Z.Countable := by
    let E := fun n : ℕ => {s | s ∈ Icc (1 / ((n : ℝ) + 1)) T ∧ Q s = 0}
    have hE : (⋃ n, E n).Countable :=
      countable_iUnion fun n => (finite_zeros ha hn (by positivity)).countable
    apply hE.mono
    intro s h
    obtain ⟨n, he⟩ := exists_nat_one_div_lt h.1.1
    exact mem_iUnion.mpr ⟨n, ⟨he.le, h.1.2⟩, h.2⟩
  by_contra! h
  exact hne (atomic_ext hc hμ hν fun s hs => h s hs.1)

lemma gap {Q : ℝ → ℝ} {s : ℝ} (ha : AnalyticOnNhd ℝ Q (Ioi 0))
    (hn : ∃ t, 0 < t ∧ Q t ≠ 0) (hs : 0 < s) :
    ∃ l u v t : ℝ, 0 < l ∧ l < v ∧ v < s ∧ s < t ∧ t < u ∧ Q t ≠ 0 ∧ Q v ≠ 0 ∧
      ∀ z, z ≠ s → Q z = 0 → z ≤ l ∨ u ≤ z := by
  have h : ∀ᶠ z in 𝓝[≠] s, Q z ≠ 0 := by
    by_contra hh
    have hf : ∃ᶠ z in 𝓝[≠] s, Q z = 0 := hh
    obtain ⟨x,hx,hxn⟩ := hn
    exact hxn (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi hs hf hx)
  obtain ⟨V,hV,hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨l,u,⟨hls,hsu⟩,hl⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV (Ioi_mem_nhds hs))
  have hpos : 0 ≤ l := by
    by_contra! hneg
    exact lt_irrefl (0 : ℝ) (hl (show (0:ℝ) ∈ Ioo l u from ⟨hneg,hs.trans hsu⟩)).2
  obtain ⟨l',hll',hl's⟩ := exists_between hls
  obtain ⟨v,hlv,hvs⟩ := exists_between hl's
  obtain ⟨t,hst,htu⟩ := exists_between hsu
  have hne (z : ℝ) (hz : z ∈ Ioo l u) (hns : z ≠ s) : Q z ≠ 0 :=
    hVsub ⟨(hl hz).1, hns⟩
  refine ⟨l',u,v,t,hpos.trans_lt hll',hlv,hvs,hst,htu,hne t ⟨hls.trans hst,htu⟩ hst.ne',
    hne v ⟨hll'.trans hlv,hvs.trans hsu⟩ hvs.ne, ?_⟩
  intro z hns hz
  by_contra! he
  exact hne z ⟨hll'.trans he.1,he.2⟩ hns hz

end Uniq
end HeatBoundary
