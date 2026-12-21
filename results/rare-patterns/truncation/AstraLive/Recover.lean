import AstraLive.Limits

open Real Filter Topology
namespace SparseHits

theorem recover (m b v d : ℕ × ℕ → ℝ) (t : ℝ)
    (hd : Tendsto d iter (𝓝 0)) (hb : ∀ z, 0 ≤ b z)
    (hmean : Upper (fun z => m z + b z) t)
    (hsecond : Upper (fun z => v z + (m z)^2) (t^2 + t))
    (low : ∀ᶠ z in iter, m z - d z * m z ≤ v z)
    (u : ℕ × ℕ → ℝ) (hu : Tendsto u iter (𝓝 (exp (-t))))
    (hu' : ∀ᶠ z in iter, exp (-m z / (1-d z)) ≤ u z) :
    Tendsto (fun z => |m z-t| + |v z-t| + b z) iter (𝓝 0) := by
  have hm : Tendsto m iter (𝓝 t) := by
    refine tendsto_order.mpr ⟨?_, fun c hc => (hmean c hc).mono fun z hz =>
      lt_of_le_of_lt (le_add_of_nonneg_right (hb z)) hz⟩
    intro c hc
    have lim := (tendsto_const_nhds (x := -c) |>.div (hd.const_sub 1) (by norm_num)).rexp
    rw [sub_zero, div_one] at lim
    filter_upwards [hu.eventually_lt lim (exp_lt_exp.mpr (neg_lt_neg hc)),
      hd.eventually (gt_mem_nhds zero_lt_one),hu'] with z h hn hz
    by_contra! hf
    exact h.not_ge ((exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hf)
      (sub_nonneg.mpr hn.le))).trans hz)
  have hv : Tendsto v iter (𝓝 t) := by
    rw [tendsto_order]
    constructor
    · intro c hc
      have h := hm.sub (hd.mul hm)
      rw [zero_mul, sub_zero] at h
      exact ((h.eventually_const_lt hc).and low).mono fun _ hx => hx.1.trans_le hx.2
    intro c hc
    have a : t^2+t < t^2+t+(c-t)/2 := by linarith
    have l := (hm.pow 2).eventually_const_lt (show t^2-(c-t)/2 < t^2 by linarith)
    filter_upwards [hsecond _ a,l] with z hz h
    linarith
  have hbad : Tendsto b iter (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall fun z => hc.trans_le (hb z), ?_⟩
    intro c hc
    filter_upwards [hmean (t+c/2) (by linarith),
      hm.eventually_const_lt (show t-c/2 < t by linarith)] with z h1 h2
    linarith
  simpa only [sub_self,abs_zero,add_zero] using
    (((hm.sub_const t).abs.add (hv.sub_const t).abs).add hbad)

end SparseHits
