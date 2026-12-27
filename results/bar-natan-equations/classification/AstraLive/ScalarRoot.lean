import AstraLive.ScalarE
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

private lemma D_bot : Tendsto D atBot (𝓝 0) := by
  have hE : Tendsto E atTop atTop := by
    refine (tendsto_mul_exp_add_div_pow_atTop 1 (-1) 1 one_pos).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [E,hx.ne',sub_eq_add_neg]
  exact tendsto_inv_atTop_zero.comp (hE.comp tendsto_neg_atBot_atTop)

lemma ltD (x : ℝ) : x < D x := by
  have h := D_rule x
  have h' := mul_pos (Dp x) (exp_pos (-x))
  linarith

lemma root_exists {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ∃! z : ℝ, a * D z + b * D (z + t) = 1 := by
  let f (z : ℝ) := a * D z + b * D (z+t)
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun z => (anaD z).continuousAt
  have hf : Continuous f := (continuous_const.mul hc).add
    (continuous_const.mul (hc.comp (continuous_id.add continuous_const)))
  have hlow : Tendsto f atBot (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => x+t) atBot atBot :=
      tendsto_atBot.2 fun r => (eventually_le_atBot (r-t)).mono
        (fun x hx => by linarith)
    simpa only [mul_zero,add_zero,Function.comp_apply,f] using
      (D_bot.const_mul a).add ((D_bot.comp hh).const_mul b)
  obtain ⟨l,hl⟩ := (hlow.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  have hr : 1 ≤ f (1/a) := by
    have h := mul_lt_mul_of_pos_left (ltD (1/a)) ha
    rw [mul_one_div_cancel ha.ne'] at h
    unfold f
    linarith [mul_pos hb (Dp (1/a+t))]
  obtain ⟨z,hz⟩ := intermediate_value_univ l (1/a) hf ⟨le_of_lt hl,hr⟩
  have hm : StrictMono f := fun x y hxy => add_lt_add
    (mul_lt_mul_of_pos_left (incD hxy) ha)
    (mul_lt_mul_of_pos_left (incD (add_lt_add_left hxy t)) hb)
  exact ⟨z,hz,fun x hx => hm.injective (hx.trans hz.symm)⟩

end
end BarNatan.AnalyticPair
