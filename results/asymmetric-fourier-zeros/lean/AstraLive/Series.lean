import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

open FourierTransform
open scoped FourierTransform


open Filter Topology
namespace AsymmetricFourier.SeriesHelper

variable {ι : Type} (f : ι → SchwartzMap ℝ ℂ)
    (h : ∀ p k : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ p k (f i)))

include h

lemma pointwise (x : ℝ) : Summable (fun i => f i x) :=
  .of_norm_bounded (h 0 0) (fun i => SchwartzMap.norm_le_seminorm ℂ (f i) x)

/-- Smooth series converge in every weighted derivative bound. -/
lemma decay (p k : ℕ) (x : ℝ) :
    ‖x‖ ^ p * ‖iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x‖ ≤
      ∑' i, SchwartzMap.seminorm ℂ p k (f i) := by
  have he := iteratedFDeriv_tsum_apply
    (𝕜 := ℝ) (N := ⊤) (f := fun i => ⇑(f i))
    (v := fun k i => SchwartzMap.seminorm ℂ 0 k (f i))
    (fun i => (f i).smooth ⊤) (fun n _ => h 0 n)
    (fun n i y _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f i) n y)
    (k := k) le_top x
  rw [he]
  have hnorm : Summable (fun i => ‖iteratedFDeriv ℝ k (f i) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f i) k x) (h 0 k)
  apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm)
    (pow_nonneg (norm_nonneg x) p))
  rw [← tsum_mul_left]
  exact (hnorm.mul_left _).tsum_le_tsum (fun i => SchwartzMap.le_seminorm ℂ p k (f i) x) (h p k)

noncomputable def series (f : ι → SchwartzMap ℝ ℂ)
    (h : ∀ p k : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ p k (f i))) :
    SchwartzMap ℝ ℂ where
  toFun x := ∑' i, f i x
  smooth' := contDiff_tsum
    (𝕜 := ℝ) (N := ⊤) (f := fun i => ⇑(f i))
    (v := fun k i => SchwartzMap.seminorm ℂ 0 k (f i))
    (fun i => (f i).smooth ⊤) (fun n _ => h 0 n)
    (fun n i y _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f i) n y)
  decay' := fun p k => ⟨_, decay f h p k⟩


lemma remainder (s : Finset ι) (p k : ℕ) :
    SchwartzMap.seminorm ℂ p k (series f h - ∑ i ∈ s, f i) ≤
      ∑' i : {x // x ∉ s}, SchwartzMap.seminorm ℂ p k (f i) := by
  let g : {x // x ∉ s} → SchwartzMap ℝ ℂ := fun i => f i
  have hg : ∀ p k : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ p k (g i)) :=
    fun p k => (h p k).subtype _
  have he : series f h - ∑ i ∈ s, f i = series g hg := by
    apply sub_eq_iff_eq_add'.mpr
    ext x
    rw [add_apply, sum_apply]
    exact ((pointwise f h x).sum_add_tsum_compl (s := s)).symm
  rw [he]
  exact SchwartzMap.seminorm_le_bound ℂ p k _ (tsum_nonneg (fun _ =>
    apply_nonneg _ _)) (decay g hg p k)


lemma converges : HasSum f (series f h) := by
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 (series f h))
  apply ((schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ _).mpr
  rintro ⟨p,k⟩ ε hε
  have ht := tendsto_tsum_compl_atTop_zero (fun i => SchwartzMap.seminorm ℂ p k (f i))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs
  rw [← map_neg_eq_map, neg_sub]
  exact lt_of_le_of_lt (remainder f h s p k) hs

omit h in
lemma eval {F : SchwartzMap ℝ ℂ} (hs : HasSum f F) (x : ℝ) :
    HasSum (fun i => f i x) (F x) :=
  (BoundedContinuousFunction.evalCLM ℂ x).hasSum
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ).hasSum hs)
end AsymmetricFourier.SeriesHelper

theorem AsymmetricFourier.Series :
    ∀ (ι : Type) [Countable ι] (f : ι → SchwartzMap ℝ ℂ),
    (∀ p k : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ p k (f i))) →
    ∃ F : SchwartzMap ℝ ℂ, (∀ x : ℝ, HasSum (fun i => f i x) (F x)) ∧
      (∀ x : ℝ, HasSum (fun i => 𝓕 (f i) x) (𝓕 F x)) := by
  intro ι _ f h
  have hs := AsymmetricFourier.SeriesHelper.converges f h
  exact ⟨_, AsymmetricFourier.SeriesHelper.eval f hs,
    AsymmetricFourier.SeriesHelper.eval _ ((fourierCLM ℂ _).hasSum hs)⟩
