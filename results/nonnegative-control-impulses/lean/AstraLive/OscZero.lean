import AstraLive.OscRec
import AstraLive.OscSites
import AstraLive.OscGrid
import Mathlib.Analysis.Analytic.Composition

namespace NonnegativeControl
open Filter Topology

private lemma bound_grid {L : List ℂ} {Ω U : ℝ} (hU : 0 < U)
    (hs : L.Pairwise (fun a b => a.im ≤ b.im))
    (hb : ∀ u ∈ L, |u.im| ≤ Ω)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hn : ∃ t, f t ≠ 0)
    (ha : ∀ σ δ : ℝ, annih (L.map fun a => Complex.exp (δ * a))
      (fun j => (f ((j:ℝ)*δ+σ) : ℂ)))
    (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Set.Icc 0 U ∧ f t < 0)
    (hp : ∀ t ∈ D, ∀ u ∈ D, t < u → ∃ s ∈ Set.Ioo t u, 0 < f s) :
    2 * (D.card : ℝ) ≤ (L.length : ℝ) + 1 + Ω * U / Real.pi := by
  have ht : Tendsto (fun M : ℕ => U / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ M : ℕ in atTop, U / M * Ω < Real.pi / 2 :=
    (ht.mul_const Ω).eventually_lt_const (by rw [zero_mul]; positivity)
  have he : Real.pi * (2 * (D.card : ℝ) - 2) ≤ (L.length - 1 : ℝ) * Real.pi + U * Ω := by
    have hlim : Tendsto (fun M : ℕ => (Real.pi - 2*(U/M)*Ω) * (2*(D.card:ℝ)-2)) atTop
        (𝓝 (Real.pi * (2*(D.card:ℝ)-2))) := by
      simpa using (tendsto_const_nhds (x := Real.pi) |>.sub ((ht.const_mul 2).mul_const Ω)
        |>.mul_const (2*(D.card:ℝ)-2))
    apply le_of_tendsto hlim
    filter_upwards [hsmall,grid_flips f hf hn hU D hd hp,eventually_gt_atTop 0] with M hM hw hm
    obtain ⟨σ,hx,hc⟩ := hw
    let x := fun i : ℕ => f ((i:ℝ)*(U/M)+σ)
    have h := flips_le (x := x) (δ := U/M) (by positivity) hs hb hx (ha σ _) hM
    rw [mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ Real.pi - 2*(U/M)*Ω)) h
    rw [sub_le_iff_le_add]
    exact_mod_cast hc
  rw [← sub_le_iff_le_add',le_div_iff₀ Real.pi_pos]
  linarith

theorem count_zeros {L : List ℂ} {Ω T : ℝ} (hT : 0 < T)
    (hs : L.Pairwise (fun a b => a.im ≤ b.im))
    (hb : ∀ u ∈ L, |u.im| ≤ Ω)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hn : ∃ t, f t ≠ 0)
    (hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t)
    (ha : ∀ ε τ σ δ : ℝ, annih (L.map fun a => Complex.exp (δ * a))
      (fun j => ((f ((j:ℝ)*δ+σ) - ε*f ((j:ℝ)*δ+σ+τ) : ℝ) : ℂ)))
    (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Set.Icc 0 T ∧ f t = 0) :
    2 * (D.card : ℝ) ≤ (L.length : ℝ) + 1 + Ω * T / Real.pi := by
  have hc : Continuous (fun u : ℝ => (L.length:ℝ) + 1 + Ω * u / Real.pi) := by fun_prop
  apply ge_of_tendsto ((hc.tendsto T).mono_left (nhdsWithin_le_nhds (s := Set.Ioi T)))
  filter_upwards [eventually_mem_nhdsWithin] with U hU
  obtain ⟨ε,τ,H,hg,he,h₁,h₂⟩ := negative_sites f hf hn hT hU hp D hd
  rw [← he]
  refine bound_grid (hT.trans hU) hs hb (f := fun t => f t - ε*f (t+τ)) ?_ hg (ha ε τ) H h₁ h₂
  intro t ht
  have h : AnalyticAt ℝ (fun u : ℝ => u + τ) t := analyticAt_id.add analyticAt_const
  have hh : AnalyticAt ℝ (fun u => f (u+τ)) t := (hf _ (Set.mem_univ _)).comp h
  exact (hf t ht).sub (analyticAt_const.mul hh)

end NonnegativeControl
