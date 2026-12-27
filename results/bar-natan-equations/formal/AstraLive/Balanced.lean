import AstraLive.Parametrization

namespace BarNatan
noncomputable section

private def gap (p : R × R) := p.2 - p.1 + swap (p.2 - p.1) - 1

private lemma gap_id {p : R × R} (hp : solves p) :
    x * gap p = s * (p.2 - swap p.1 - half) := by
  have hs := ((solves_iff p).mp hp).2
  rw [u,map_add,map_mul,map_mul,sx,sy,t] at hs
  unfold gap s
  rw [map_sub]
  linear_combination hs + x * half_add

private lemma root_gap {F : R} (hF : (1 - y * F) * E s = E x)
    {p : R × R} (hp : solves p) :
    B F (swap F) t (u p) = gap p * (E (-u p) * E (-(u p+t))) := by
  have hq := q_of_r4 hF hp.1
  have hq' := congrArg swap hq
  rw [map_mul,swap_E (show cc (-u p) = 0 by simp),map_neg,((solves_iff p).mp hp).2] at hq'
  unfold B gap
  rw [← hq',← hq]
  ring

private lemma balance_iff {F : R} (hF : (1 - y * F) * E s = E x)
    {p : R × R} (hp : solves p) :
    p.2 = swap p.1 + half ↔ B F (swap F) t (u p) = 0 := by
  have hu (a : R) (ha : cc a = 0) : E a ≠ 0 :=
    (cc_unit (w := E a) (by rw [E_cc ha]; exact one_ne_zero)).ne_zero
  rw [root_gap hF hp,mul_eq_zero,or_iff_left (mul_ne_zero (hu _ (by simp)) (hu _ (by simp)))]
  have h := gap_id hp
  constructor
  · intro hb
    apply mul_left_cancel₀ sx_ne
    rw [h,hb]
    ring
  · intro hg
    rw [hg, mul_zero] at h
    have := (mul_eq_zero.mp h.symm).resolve_left sum_ne
    linear_combination this

private lemma swap_root {F z : R} (hc : cc F = 1/2) (hz : cc z = 0)
    (h : B F (swap F) t z = 0) : swap z = z + t := by
  have hg := (cc_swap_eq F).trans hc
  have h' := congrArg swap h
  unfold B at h'
  simp only [map_sub,map_add,map_mul,map_zero,swap_swap,swap_E (show cc (-z) = 0 by simp [hz]),
    swap_E (show cc (-(z+t)) = 0 by simp [hz]),map_neg,st] at h'
  have he : swap z - t = z := by
    apply (B_root hc hg ct).unique _ ⟨hz,h⟩
    refine ⟨by simp [cc_swap_eq,hz],?_⟩
    unfold B
    rw [sub_add_cancel]
    rw [← sub_eq_add_neg (swap z) t] at h'
    linear_combination h'
  exact sub_eq_iff_eq_add.mp he

/-- The balanced root agrees modulo the sum with any solution. -/
private lemma root_recover {F z : R} (hc : cc F = 1/2)
    (hF : (1-y*F)*E s = E x) (hz : cc z = 0) (h : B F (swap F) t z = 0) :
    s ∣ e (-z) - E x := by
  obtain ⟨p,⟨hp,_⟩,_⟩ := of_parameter 0 (map_zero _)
  have hgap : s ∣ gap p := cancel_x_dvd ⟨_,gap_id hp⟩
  have hg := (cc_swap_eq F).trans hc
  obtain ⟨w,hw,he⟩ := B_diff hc hg ct (cu p) hz
  rw [h,sub_zero,root_gap hF hp] at he
  have hdiv : s ∣ u p - z := by
    apply (cc_unit (w := w) (by rw [hw]; norm_num)).dvd_mul_right.mp
    rw [← he]
    exact dvd_mul_of_dvd_left hgap _
  obtain ⟨v,⟨hv,hev⟩,_⟩ := e_root (E_cc ct)
  rw [mod_sum hv hev hz]
  have hh := dvd_sub ((mod_sum hv hev (cu p)).mp (anti hp.1)) hdiv
  rwa [show v + u p - (u p - z) = v + z by ring] at hh

theorem balanced : ∃! p, r4 p ∧ twist p := by
  obtain ⟨F,hc,hF⟩ := coord
  obtain ⟨z,⟨hz,h⟩,root⟩ := B_root hc ((cc_swap_eq F).trans hc) ct
  obtain ⟨p,⟨hp,he⟩,uniq⟩ := recover hF hz (root_recover hc hF hz h)
  have hp' : solves p := (solves_iff p).mpr ⟨hp,by rw [he]; exact swap_root hc hz h⟩
  refine ⟨p,(twist_iff p).mpr ⟨hp',(balance_iff hF hp').mpr (by rw [he,h])⟩,?_⟩
  intro q hq
  obtain ⟨hs,hb⟩ := (twist_iff q).mp hq
  exact uniq q ⟨hq.1,root _ ⟨cu q,(balance_iff hF hs).mp hb⟩⟩

end
end BarNatan
