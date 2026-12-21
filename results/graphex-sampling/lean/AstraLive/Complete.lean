import AstraLive.Cauchy
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Topology
namespace VertexSample
namespace CompleteAux

variable {a : ℕ → Dist} {μ : Dist} {f : Obs}

theorem radius (hf : Bdd f) : ∃ C : ℝ, 0 < C ∧ ∀ G, |f G| ≤ C := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _),
    fun G => (hC G).trans (le_max_left _ _)⟩

theorem pointwise (h : TV a μ) (hf : Bdd f) :
    Tendsto (fun n => a n f) atTop (𝓝 (μ f)) := by
  obtain ⟨C, hC, hu⟩ := radius hf
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h C hC (ε/2) (half_pos he)] with n hn
  rw [Real.dist_eq]
  exact (hn f hf.1 hu).trans_lt (half_lt_self he)

theorem limits (hc : CauchyTV a) :
    ∃ ν : Dist, ∀ f, Bdd f → Tendsto (fun n => a n f) atTop (𝓝 (ν f)) := by
  have h : ∀ f, ∃ z : ℝ, Bdd f → Tendsto (fun n => a n f) atTop (𝓝 z) := by
    intro g
    by_cases hg : Bdd g
    · obtain ⟨C, hC, hu⟩ := radius hg
      have ht : CauchySeq (fun n => a n g) := by
        apply Metric.cauchySeq_iff.mpr
        intro ε he
        obtain ⟨N, hN⟩ := hc C hC (ε/2) (half_pos he)
        refine ⟨N, fun n hn m hm => ?_⟩
        rw [Real.dist_eq]
        exact (hN n hn m hm g hg.1 hu).trans_lt (half_lt_self he)
      obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete ht
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hf => (hg hf).elim⟩
  choose ν hν using h
  exact ⟨ν, hν⟩

end CompleteAux
open CompleteAux

/-- Completeness for graph laws in the invariant expectation representation.
The same Cauchy modulus works on the whole ball after passage to the limit. -/
theorem complete_tv {a : ℕ → Dist} (ha : ∀ n, Law (a n)) (hc : CauchyTV a)
    (ht : ∀ m, Test (tail m)) : ∃ μ, Law μ ∧ TV a μ := by
  obtain ⟨μ, hμ⟩ := limits hc
  have tv : TV a μ := by
    intro C hC ε he
    obtain ⟨N, hN⟩ := hc C hC ε he
    filter_upwards [eventually_ge_atTop N] with n hn
    intro f hi hu
    have hf := hμ f ⟨hi, C, hu⟩
    exact le_of_tendsto ((tendsto_const_nhds (x := a n f)).sub hf).abs
      ((eventually_ge_atTop N).mono (fun m hm => hN n hn m hm f hi hu))
  refine ⟨μ, ⟨?_, ?_, ?_⟩, tv⟩
  · intro c
    have ht' := hμ (fun _ => c) ⟨fun _ _ => rfl, |c|, fun _ => le_rfl⟩
    simp only [fun n => (ha n).const c] at ht'
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  · intro f g k hf hg hk c hfg
    exact le_of_tendsto_of_tendsto (hμ f hf)
      ((hμ g hg).add ((tendsto_const_nhds (x := c)).mul (hμ k hk)))
      (Eventually.of_forall fun n => (ha n).compare hf hg hk c hfg)
  · intro ε he
    obtain ⟨n, hn⟩ := (tv 1 zero_lt_one (ε/2) (half_pos he)).exists
    obtain ⟨m, hm⟩ := (ha n).tight (ε/2) (half_pos he)
    refine ⟨m, ?_⟩
    linarith only [hm, (abs_le.mp (hn _ (ht m).1 (ht m).2)).1]

theorem tv_cauchy {a : ℕ → Dist} {μ : Dist} (h : TV a μ) : CauchyTV a := by
  intro C hC ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h C hC (ε/2) (half_pos he))
  refine ⟨N, ?_⟩
  intro n hn m hm f hi hu
  calc
    _ ≤ |a n f - μ f| + |a m f - μ f| := by
      rw [abs_sub_comm (a m f) (μ f)]
      exact abs_sub_le _ _ _
    _ ≤ ε/2 + ε/2 := add_le_add (hN n hn f hi hu) (hN m hm f hi hu)
    _ = ε := add_halves ε

theorem tv_unique {a : ℕ → Dist} {μ ν : Dist} (h : TV a μ) (k : TV a ν) :
    Same μ ν := by
  intro f hf
  exact tendsto_nhds_unique (pointwise h hf) (pointwise k hf)

end VertexSample
