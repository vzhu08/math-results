import AstraLive.Bend
import AstraLive.Quadrature
import AstraLive.Interpolation

open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh

theorem gap_ineq {E : Set ℝ} (hE : IsCompact E)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0)
    {N : ℕ} (hN : 0 < N) {t b v D : ℝ} (ht : t < b) (hv : b < v)
    (he : ∀ x ∈ E, x < t ∨ v < x) (hD : D ≠ 0)
    (h : ∀ r : Fin N → ℝ, D * ev N r b =
      (∫ s, ev N r s ∂μ) - (∫ s, ev N r s ∂ν)) (q : Fin N → ℝ) :
    |D| * min |ev N q t| |ev N q v| ≤
      (∫ s, |ev N q s| ∂μ) + (∫ s, |ev N q s| ∂ν) := by
  obtain ⟨m, hm, x, w, hx, hxE, hw, hcost⟩ := quadrature N hE hμ hν q
  obtain ⟨hh, hd⟩ := powers N hN
  exact (interpolation hN hm hh hd (w := w) hx ht hv (fun i => he _ (hxE i))
    hD (fun r => (h r).trans (hw r)) q).trans hcost

end HeatBoundary.Mesh
