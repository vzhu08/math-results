import AstraLive.Contraction
import AstraLive.SeriesDiff

namespace BarNatan
noncomputable section

def B (F G t z : R) := F * E (-(z+t)) + G * E (-z) - E (-z) * E (-(z+t))

theorem B_diff {F G t a b : R} (hF : cc F = 1/2) (hG : cc G = 1/2)
    (ht : cc t = 0) (ha : cc a = 0) (hb : cc b = 0) :
    ∃ w : R, cc w = 1/2 ∧ B F G t a - B F G t b = (a - b) * w := by
  have ha' : cc (-a) = 0 := by rw [map_neg,ha,neg_zero]
  have hb' : cc (-b) = 0 := by rw [map_neg,hb,neg_zero]
  have hat : cc (-(a+t)) = 0 := by rw [map_neg,map_add,ha,ht,add_zero,neg_zero]
  have hbt : cc (-(b+t)) = 0 := by rw [map_neg,map_add,hb,ht,add_zero,neg_zero]
  obtain ⟨u,hu,he⟩ := E_diff ha' hb'
  obtain ⟨v,hv,hf⟩ := E_diff hat hbt
  refine ⟨(E (-a)-F)*v + (E (-(b+t))-G)*u,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_sub,map_sub,hu,hv,hF,hG,E_cc ha',E_cc hbt]
    norm_num
  · unfold B
    rw [sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp hf]
    ring

theorem B_root {F G t : R} (hF : cc F = 1/2) (hG : cc G = 1/2) (ht : cc t = 0) :
    ∃! z : R, cc z = 0 ∧ B F G t z = 0 := by
  refine solve_series (B F G t) (1/2) (by norm_num) ?_
    (fun _ _ ha hb => B_diff hF hG ht ha hb)
  have hnt : cc (-t) = 0 := by rw [map_neg,ht,neg_zero]
  unfold B
  rw [zero_add,neg_zero,map_sub,map_add,map_mul,map_mul,map_mul,
    hF,hG,E_cc hnt,E_cc (map_zero cc)]
  norm_num

theorem e_diff {a b : R} (ha : cc a = 0) (hb : cc b = 0) :
    ∃ w : R, cc w = 1 ∧ e a - e b = (a - b) * w := by
  obtain ⟨u,_,hu⟩ := E_diff ha hb
  refine ⟨E a + b*u,?_,?_⟩
  · rw [map_add,map_mul,hb,zero_mul,add_zero,E_cc ha]
  · unfold e
    rw [sub_eq_iff_eq_add.mp hu]
    ring

theorem e_root {v : R} (hv : cc v = 1) : ∃! z : R, cc z = 0 ∧ e z = v := by
  have hzero : cc (e 0 - v) = 0 := by
    unfold e
    rw [zero_mul,add_zero,map_sub,map_one,hv,sub_self]
  have hd (a b : R) (ha : cc a = 0) (hb : cc b = 0) :
      ∃ w : R, cc w = 1 ∧ e a - v - (e b - v) = (a - b) * w := by
    rw [sub_sub_sub_cancel_right]
    exact e_diff ha hb
  simpa only [sub_eq_zero] using solve_series (fun z => e z - v) 1 one_ne_zero hzero hd

end
end BarNatan
