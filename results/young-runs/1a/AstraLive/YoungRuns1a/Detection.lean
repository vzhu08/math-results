import AstraLive.YoungRuns1a.CornerLimit

namespace YoungRuns1a
open Filter Topology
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

theorem cutRay_alternant (x : ℝ) : alternant (0,0) (cutRay x) =
    offset x ^ 3 * ((2+offset x) / (1+offset x)^2) := by
  obtain ⟨hx,hy,hz⟩ := cutRay_turn x
  have hn : 1+offset x ≠ 0 := hx ▸ (show X (cutRay x) ≠ 0 from turn_ne .xyz 0 _)
  rw [base_alternant,hx,hy,hz,inv_inv,inv_one]
  field_simp
  ring

theorem Setup.right_value (S : Setup) :
    conj (S.H.right source 0) = cubicRate * 2 := by
  have hu := ((S.H.sr source).continuous.tendsto 0).comp joint_limit
  have hv := (continuous_star.tendsto _).comp hu
  have hw := (offset_rate.pow 3).mul
    ((offset_limit.const_add 2).div ((offset_limit.const_add 1).pow 2) (by norm_num))
  simp only [add_zero,one_pow,div_one] at hw
  apply tendsto_nhds_unique hv
  apply hw.congr'
  filter_upwards [cutRay_small S.box.pos,self_mem_nhdsWithin] with x hx hx'
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx'
  have he := S.H.hr 0 (by rw [norm_zero]; exact S.box.pos.le) _ hx source
  change signal (delta (liftCell (0,0))) (cutRay x) =
    (vand (cutRay x) : ℂ) * S.H.right source (joint x) at he
  rw [signal_delta,cutRay_vand,Complex.ofReal_pow] at he
  have hc := congrArg (conj : ℂ → ℂ) he
  rw [starRingEnd_self_apply,map_mul,map_pow,Complex.conj_ofReal,cutRay_alternant] at hc
  change _ = conj (S.H.right source (joint x))
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  rw [← hc]
  simp only [Pi.div_apply]
  field_simp

theorem Setup.right_ne (S : Setup) : S.H.right source 0 ≠ 0 := by
  intro he
  have hh := S.right_value
  rw [he,map_zero] at hh
  exact (mul_ne_zero cubicRate_ne (by norm_num : (2:ℂ) ≠ 0)) hh.symm

end
end YoungRuns1a
