import AstraLive.LocalMotion
noncomputable section
namespace LocalPose
open Filter Topology


variable {d z : ℕ → ℝ} {a : ℝ}

lemma interior (ht : Tendsto d atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 a))
    {b : ℝ} (hb : 0 < b ∧ b < 1) :
    ∀ᶠ n in atTop, 0 < b + d n*z n ∧ b + d n*z n < 1 := by
  have h : Tendsto (fun n => b + d n*z n) atTop (𝓝 b) := by
    simpa using (ht.mul hz).const_add b
  exact (h.eventually (lt_mem_nhds hb.1)).and (h.eventually (gt_mem_nhds hb.2))

lemma upper (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 a)) (ha : a < 0) :
    ∀ᶠ n in atTop, 0 < 1 + d n*z n ∧ 1 + d n*z n < 1 := by
  have h : Tendsto (fun n => 1 + d n*z n) atTop (𝓝 1) := by
    simpa using (ht.mul hz).const_add 1
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one),hz.eventually (gt_mem_nhds ha)]
    with n hn hneg
  exact ⟨hn,add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (hd n) hneg)⟩

lemma lower (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 a)) (ha : 0 < a) :
    ∀ᶠ n in atTop, 0 < d n*z n ∧ d n*z n < 1 := by
  have h : Tendsto (fun n => d n*z n) atTop (𝓝 0) := by simpa using ht.mul hz
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),hz.eventually (lt_mem_nhds ha)]
    with n hn hpos
  exact ⟨mul_pos (hd n) hpos,hn⟩

lemma endpoints (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ t : ℝ, 0 < t ∧ t < 1 → g t ≤ h t)
    (t : ℝ) (ht : t = 0 ∨ t = 1) : g t ≤ h t := by
  have hs : Set.Ioo (0:ℝ) 1 ⊆ {x | g x ≤ h x} := fun x hx => he x hx
  apply closure_minimal hs (isClosed_le hg hh)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  rcases ht with rfl | rfl <;> simp

end LocalPose
end
