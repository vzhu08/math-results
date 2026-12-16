import AstraLive.HResidualColumns
import AstraLive.HWaveDecay

/- H specialization of Normalizer. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

structure Normalizer (a : ℝ) where
  F : Operator
  B : Operator
  Q : rapidSpace ≃ₗ[ℂ] rapidSpace
  wave : Represents (localWave a 0) F
  defect : Represents (residualColumns a 0) B
  agrees : ∀ u : rapidSpace, (Q u).val = (correctedBase a F+B) u.val

theorem normalization : ∀ᶠ a in 𝓝[>] (0:ℝ), Nonempty (Normalizer a) := by
  filter_upwards [inverse_of_residual, tiny_residual] with a hi ht
  obtain ⟨F,hf,hi⟩ := hi
  obtain ⟨B,hb⟩ := ht.bound.operator (by norm_num) ht.1
  obtain ⟨Q,hq⟩ := hi B (fun _ hu => hb.small ht.bound ht.1 (finite_rapid hu)) (ht.smoothing hb)
  exact ⟨F,B,Q,hf,hb,hq⟩

def correctionColumn (a s : ℝ) : Columns := localWave a s + residualColumns a s

theorem Normalizer.product {a : ℝ} (N : Normalizer a) (h : Admissible a 0)
    (ht : Tiny (residualColumns a 0)) (u : rapidSpace) :
    ∀ x, (N.Q u).val.val x = ((scaleM a : ℂ) • L criticalH u.val : Lattice).val x +
      fill (coeffIntegral (correctionColumn a 0) (signal u.val)) x := by
  intro x
  rw [N.agrees, correctedBase, add_apply, add_apply, smul_apply,
    lp.coeFn_add, lp.coeFn_add, N.wave _ u.property, N.defect _ u.property,Pi.add_apply,Pi.add_apply,add_assoc]
  congr 1

  simp only [Pi.add_apply,fill,coeffIntegral,correctionColumn,add_mul]
  split
  · exact (integral_add (integrable_torus ((localWave_continuous h.1 h.2 _).mul
        (signal_continuous u.property)))
      (integrable_torus ((ht.1 _).mul (signal_continuous u.property)))).symm
  · exact zero_add _

/-- The critical coefficient of the approximate product is bijective
on the rapid subspace. The right hand side is the explicit formula
for the full lattice, including points outside the quadrant. -/
theorem critical_normalization :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ Q : rapidSpace ≃ₗ[ℂ] rapidSpace, ∀ u : rapidSpace,
      ∀ x, (Q u).val.val x = ((scaleM a : ℂ) • L criticalH u.val : Lattice).val x +
        fill (fun p => ∫ θ,
          ((cutoff a θ : ℂ) * wave (radialT 0) (X θ) (Y θ) (Z θ) p.1 p.2 +
           (cutoff a θ : ℂ) * (residue (0,θ) p.1 p.2 / lambda 0 θ)) *
          signal u.val θ ∂torus) x := by
  filter_upwards [normalization,admissible_small,tiny_residual,self_mem_nhdsWithin]
    with a h ha ht hp
  obtain ⟨N⟩ := h
  exact ⟨N.Q,N.product (ha 0 (by rw [norm_zero]; exact le_of_lt hp)) ht⟩

end
end YoungRuns1b
