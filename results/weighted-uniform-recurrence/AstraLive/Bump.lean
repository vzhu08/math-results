import AstraLive.Defs
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Topology
namespace URec

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

omit [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] in
theorem bump (x : X) (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ a : X → ℝ, Continuous a ∧ a x = 1 ∧ (∀ y, 0 ≤ a y ∧ a y ≤ 1) ∧
      ∀ y, a y ≠ 0 → y ∈ U := by
  have : CompletelyRegularSpace X :=
    CompletelyRegularSpace.of_exists_uniformSpace ⟨IsTopologicalAddGroup.leftUniformSpace X, rfl⟩
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hu
  obtain ⟨f,hf,hf0,hout⟩ := CompletelyRegularSpace.completely_regular_isOpen x W ho hx
  refine ⟨fun y => 1 - (f y : ℝ), continuous_const.sub (continuous_subtype_val.comp hf),
    by simp [hf0], fun y => ⟨sub_nonneg.mpr (f y).2.2, sub_le_self _ (f y).2.1⟩, ?_⟩
  intro y hy
  apply hW
  by_contra hn
  have he : f y = 1 := hout (show y ∈ Wᶜ from hn)
  exact hy (by simp [he])

theorem scalar_cutoff (x : X) (hx : x ≠ 0) :
    ∃ a : X → ℝ, Continuous a ∧ a x = 1 ∧ (∀ y, 0 ≤ a y ∧ a y ≤ 1) ∧
      (∀ᶠ y in 𝓝 0, a y = 0) ∧ ∀ z : ℂ, a (z • x) ≠ 0 → 0 < z.re := by
  let f : ℂ → X := fun z => z • x
  have he : Topology.IsClosedEmbedding f := isClosedEmbedding_smul_left hx
  have h : {z : ℂ | 0 < z.re} ∈ comap f (𝓝 x) := by
    have hh := he.isEmbedding.isInducing.nhds_eq_comap (1 : ℂ)
    rw [show f 1 = x from one_smul _ _] at hh
    rw [← hh]
    exact Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (by simp : 0 < (1 : ℂ).re))
  obtain ⟨U, hu, hs⟩ := mem_comap.mp h
  obtain ⟨A, B, ha, hb, hxa, hzb, hab⟩ := t2_separation hx
  obtain ⟨a,ca,ax,ab,aw⟩ := bump x _ (inter_mem hu (ha.mem_nhds hxa))
  refine ⟨a,ca,ax,ab,?_,fun z hz => hs (aw _ hz).1⟩
  filter_upwards [hb.mem_nhds hzb] with y hy
  by_contra hn
  exact disjoint_left.mp hab (aw y hn).2 hy

end URec
