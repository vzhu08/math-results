import AstraLive.YoungRuns1a.GPairing
import AstraLive.YoungRuns1a.GPairExact
import AstraLive.YoungRuns1a.GTailReal

/-! Exhibit the original formal obstruction on the actual generating
function, independently of assuming a recurrence. -/
noncomputable section
namespace YoungRuns1a
open YoungRuns LogObstruction Filter Set
open scoped Topology

def radialTableaux (s : ℝ) := ∑' n : ℕ, (G n : ℂ) * ((1/2 - s : ℝ) : ℂ)^(3*n)

theorem radial_represented :
    radialTableaux =ᶠ[𝓝[>] 0] (fun s => actualPair s source source) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with s hs
  have ht : ‖((1/2-s : ℝ) : ℂ)‖ < 1/2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs.2).le]
    exact sub_lt_self _ hs.1
  exact (tableau_resolvent ht).tsum_eq.trans (test_mass (nearInverse s mass)).symm

theorem tableau_expansion :
    ∃ (X : Expansion ℂ ↥rapidSpace) (Q : ℕ → Polynomial ℂ),
      X.d = 3 ∧ logCoeffs Q = scalar X ∧ HasLogExpansion radialTableaux Q := by
  obtain ⟨S⟩ := setup_exists
  obtain ⟨D,h,k⟩ := S.actual_estimates cubicRate_ne adjustMass
  have ht := GJet.tail_limit S
  have hg : S.left cubicRate adjustMass (S.error cubicRate adjustMass) =
      (cornerPairing : ℂ) := by
    rw [GJet.pair_identity,GJet.pairing_exact,GJet.pairing_interpret]
  let W : WaveData D :=
    ⟨_,_,_,_,GJet.tail_source (GJet.unweighted_limit S) ht,GJet.tail_sq ht,
      S.origin_value,hg,h.k_many,h.k_low,h.b_low,h.k_first,h.b_first,S.detected cubicRate_ne S.right_ne⟩
  exact ⟨k.obstruction actual_symmetric (W.leading k), fun n => D.poly n source source,
    rfl,rfl,(k.expansion source source).congr radial_represented.symm⟩

/-- At order 3m the logarithmic degree is exactly m, for every m > 0.
Here the little-o expansion holds through every finite order from the right. -/
theorem tableau_log_degrees :
    ∃ Q : ℕ → Polynomial ℂ, HasLogExpansion radialTableaux Q ∧
      (∀ n j, n < 3*j → (Q n).coeff j = 0) ∧
      (∀ m : ℕ, 0 < m → (Q (3*m)).coeff m ≠ 0) := by
  obtain ⟨X,Q,hd,he,h⟩ := tableau_expansion
  refine ⟨Q,h,?_⟩
  have hk := exact_log_degrees X
  rw [hd,← he] at hk
  exact hk

#print axioms tableau_log_degrees

end YoungRuns1a
