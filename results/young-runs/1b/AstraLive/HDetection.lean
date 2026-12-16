import AstraLive.HRay

/-! Test the incoming coefficient on the origin mass. The alternant
identity adapts Detection from 1a to the physical angle. -/
namespace YoungRuns1b
open YoungRuns1a Filter Topology
open YoungRuns (unitOffset offset_rate offset_limit HJet)
open scoped ComplexConjugate
noncomputable section

theorem base_alternant (θ : Angle) :
    alternant (0,0) θ =
      X θ * (Z θ)⁻¹ + (Y θ * (X θ)⁻¹ + (Z θ * (Y θ)⁻¹ +
        (-(Y θ * (Z θ)⁻¹) + (-(X θ * (Y θ)⁻¹) + -(Z θ * (X θ)⁻¹))))) := by
  have hr (r : Order3) : mode (strictFreq (0,0) r) θ =
      turn r 0 θ * (turn r 2 θ)⁻¹ := by simpa [bandFreq] using strict_mode (0,0) r θ
  simp only [alternant,sum_order3,hr,sign3,one_mul,neg_one_mul]
  rfl

theorem cutRay_turn (x : ℝ) :
    X (cutRay x) = 1+unitOffset x ∧ Y (cutRay x) = 1 ∧
      Z (cutRay x) = (1+unitOffset x)⁻¹ := by
  obtain ⟨hx,hy,hz⟩ := cutRay_chart x
  simp [unitOffset,hx,hy,hz,YoungRuns.phase,Complex.exp_neg]

theorem cutRay_alternant (x : ℝ) : alternant (0,0) (cutRay x) =
    unitOffset x ^ 3 * ((2+unitOffset x) / (1+unitOffset x)^2) := by
  obtain ⟨hx,hy,hz⟩ := cutRay_turn x
  have hn : 1+unitOffset x ≠ 0 := hx ▸ (show X (cutRay x) ≠ 0 from turn_ne .xyz 0 _)
  rw [base_alternant,hx,hy,hz,inv_inv,inv_one]
  field_simp
  ring

theorem alternant_limit : HJet.Limit (fun x => alternant (0,0) (cutRay x)) 2 := by
  have hw := (offset_rate.pow 3).mul
    ((offset_limit.const_add 2).div ((offset_limit.const_add 1).pow 2) (by norm_num))
  simp only [add_zero,one_pow,div_one,show Complex.I ^ 3 = -Complex.I by
    rw [pow_succ,Complex.I_sq,neg_one_mul]] at hw
  apply hw.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [cutRay_alternant,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  simp only [Pi.div_apply]
  ring

theorem Setup.right_value (S : Setup) :
    conj (S.H.right source 0) = cubicRate * 2 := by
  have hu : HJet.Limit (fun x => alternant (0,0) (cutRay x))
      (cubicRate⁻¹ • conj (S.H.right source 0)) := by
    apply ray_limit (continuous_star.comp (S.H.sr source).continuous)
    filter_upwards [cutRay_small S.box.pos] with x hx
    have he := S.H.hr 0 (by rw [norm_zero]; exact S.box.pos.le) _ hx source
    change signal (delta (liftCell (0,0))) (cutRay x) =
      (vand (cutRay x) : ℂ) * S.H.right source (joint x) at he
    rw [signal_delta] at he
    have hc := congrArg (conj : ℂ → ℂ) he
    rw [starRingEnd_self_apply,map_mul,Complex.conj_ofReal] at hc
    rw [Complex.real_smul]
    exact hc
  rw [← hu.unique alternant_limit,smul_eq_mul,mul_inv_cancel_left₀ cubicRate_ne]

theorem Setup.right_ne (S : Setup) : S.H.right source 0 ≠ 0 := by
  intro he
  have hh := S.right_value
  rw [he,map_zero] at hh
  exact (mul_ne_zero cubicRate_ne (by norm_num : (2:ℂ) ≠ 0)) hh.symm

end
end YoungRuns1b
