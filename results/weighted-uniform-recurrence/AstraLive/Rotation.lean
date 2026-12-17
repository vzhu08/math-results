import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.Irrational

namespace URec.Ratio

open Set Filter Topology

theorem rotation :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ b : ℂ, ‖b‖ = 1 → ∀ U ∈ 𝓝 (1:ℂ), ∃ j : ℕ, ζ^j*b ∈ U := by
  obtain ⟨r,hr⟩ := dense_irrational.nonempty
  let a : AddCircle (1:ℝ) := (r : AddCircle (1:ℝ))
  have hz : DenseRange (fun n : ℤ => n • a) := by
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using (show Irrational r from hr))
  have hn : DenseRange (fun n : ℕ => n • a) := denseRange_zsmul_iff_nsmul.mp hz
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 from one_ne_zero)
  let t := AddCircle.toCircle a
  have hd : DenseRange (fun n : ℕ => t^n) := by
    have h := e.surjective.denseRange.comp hn e.continuous
    simpa [e,Function.comp_def,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_nsmul,t] using h
  refine ⟨t,Circle.norm_coe t,fun b hb U hU => ?_⟩
  have bn : b ≠ 0 := norm_ne_zero_iff.mp (by simp [hb])
  let c : Circle := ⟨b⁻¹,by change dist (b⁻¹) (0:ℂ) = 1; simp [hb]⟩
  have cf : Continuous (fun z : Circle => (z:ℂ)*b) := by fun_prop
  have pre : (fun z : Circle => (z:ℂ)*b) ⁻¹' U ∈ 𝓝 c := by
    apply cf.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 (b⁻¹*b)
    rwa [inv_mul_cancel₀ bn]
  obtain ⟨_,hw,⟨j,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd c) _ pre
  exact ⟨j,by simpa using hw⟩

end URec.Ratio
