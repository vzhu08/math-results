import AstraLive.HSetup
import AstraLive.HWeightedLimit

/-! The critical chart in HJet uses the first two angles in radians.
The Fourier chart uses the first and last angles in turns. -/
noncomputable section
namespace YoungRuns1b
open YoungRuns1a Filter Topology
open YoungRuns (HJet)

def cutRay (x : ℝ) : Angle := (x/radians,-(x/radians))
def joint (x : ℝ) : Local := (0,cutRay x)

theorem joint_limit : Tendsto joint (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous joint := by unfold joint cutRay; fun_prop
  have ht := hc.tendsto 0
  rw [show joint 0 = 0 by simp [joint,cutRay]] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem cutRay_small {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[≠] 0, ‖cutRay x‖ ≤ 2*a := by
  have hu : Tendsto cutRay (𝓝[≠] 0) (𝓝 0) :=
    (continuous_snd.tendsto (0:Local)).comp joint_limit
  exact (hu.norm.eventually (gt_mem_nhds
    (show ‖(0:Angle)‖ < 2*a by rw [norm_zero]; positivity))).mono fun _ h => le_of_lt h

theorem cutRay_vand (x : ℝ) : vand (cutRay x) = (x/radians)^3 := by
  simp only [vand,YoungRuns.wallProduct,cutRay]
  ring

theorem cutRay_chart (x : ℝ) :
    X (cutRay x) = YoungRuns.phase x ∧ Y (cutRay x) = 1 ∧
      Z (cutRay x) = YoungRuns.phase (-x) := by
  simp [cutRay,X_formula,Y_formula,Z_formula,phase_eq,
    mul_div_cancel₀ _ radians_pos.ne']

theorem ray_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {F : Local → E} (hf : Continuous F)
    (he : ∀ᶠ x in 𝓝[≠] (0:ℝ), f x = vand (cutRay x) • F (joint x)) :
    HJet.Limit f (cubicRate⁻¹ • F 0) := by
  have hr : radians ≠ 0 := radians_pos.ne'
  have hi : -Complex.I * cubicRate⁻¹ = (((radians^3)⁻¹ : ℝ) : ℂ) := by
    rw [cubicRate,Complex.ofReal_inv,Complex.ofReal_pow]
    field_simp
  rw [HJet.Limit,← mul_smul,hi,Complex.coe_smul]
  apply (((hf.tendsto 0).comp joint_limit).const_smul ((radians^3)⁻¹)).congr'
  filter_upwards [he,self_mem_nhdsWithin] with x hx hn
  have hn' : x ≠ 0 := hn
  rw [hx,cutRay_vand,← mul_smul,Function.comp_apply]
  congr 1
  field_simp

theorem on_ray (v : Lattice) (x : ℝ) :
    HJet.testWave v (0,x,0) = leftWave v (joint x) := by
  obtain ⟨hx,hy,hz⟩ := cutRay_chart x
  simp only [HJet.testWave,leftWave,joint,waveColumns,hx,hy,hz,YoungRuns.chartWave,
    YoungRuns.chartX,YoungRuns.chartY,YoungRuns.chartZ,sub_zero,YoungRuns.phase_zero]
  rfl

theorem residue_ray (x : ℝ) : YoungRuns.chartError (0,x,0) = residue (joint x) := by
  obtain ⟨hx,hy,hz⟩ := cutRay_chart x
  simp only [residue,joint,hx,hy,hz,YoungRuns.chartError,
    YoungRuns.chartX,YoungRuns.chartY,YoungRuns.chartZ,sub_zero,YoungRuns.phase_zero]
  rfl

namespace Setup
variable (S : Setup)

theorem p_limit (v : rapidSpace) :
    HJet.Limit (fun x => HJet.testWave v.val (0,x,0)) (S.p v) := by
  apply ray_limit (S.H.sl v).continuous
  filter_upwards [cutRay_small S.box.pos] with x hx
  rw [on_ray,joint,S.H.hl 0 (by rw [norm_zero]; exact S.box.pos.le) _ hx,Complex.real_smul]

theorem e_limit : HJet.Limit (HJet.rightColumn 1) S.e.val := by
  apply ray_limit (damp.continuous.comp S.H.st.continuous)
  filter_upwards [cutRay_small S.box.pos,HJet.right_lift (d := 1) (by norm_num)] with x hx hr
  refine hr.unique ?_
  rw [residue_ray]
  change YoungRuns.LiftQ 1 (vand (cutRay x) • damp (S.H.tail (joint x))) _
  rw [← damp.map_smul_of_tower]
  constructor
  · intro p hp
    exact damp_off _ hp
  · intro i j
    have he := (S.H.ht 0 (by rw [norm_zero]; exact S.box.pos.le) _ hx).coord (i,j)
    change (damp _).val (liftCell (i,j)) = _
    rw [damp_coord,joint,he]
    simp only [pow_zero,one_mul,tilt,one_pow,← mul_assoc,← mul_pow]
    norm_num

end Setup
end YoungRuns1b
