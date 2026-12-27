import AstraLive.SeriesFacts
import AstraLive.Coordinates
import AstraLive.Recover

namespace BarNatan

theorem of_parameter (K : R) (hk : swap K = K) :
    ∃! p, solves p ∧ represents K p := by
  obtain ⟨F,_,hF⟩ := coord
  obtain ⟨v,⟨hv,he⟩,hun⟩ := e_root (E_cc ct)
  let a := s * K - v
  have ha : cc a = 0 := by simp [a,hv]
  have hd : s ∣ e (-a) - E x := by
    rw [mod_sum hv he ha]
    exact ⟨K,by unfold a; ring⟩
  obtain ⟨p,⟨hp,hpa⟩,uniq⟩ := recover hF ha hd
  refine ⟨p,⟨(solves_iff p).mpr ⟨hp,?_⟩,?_⟩,?_⟩
  · rw [hpa]
    unfold a
    rw [map_sub,map_mul,hk,ss,swap_log hv he]
    ring
  · unfold represents
    rw [hpa,show s*K-a = v by unfold a; ring,he]
  · rintro q ⟨hq,hr⟩
    refine uniq q ⟨hq.1,?_⟩
    have h := hun (s*K-u q) ⟨by simp,hr⟩
    unfold a
    rw [← h]
    ring

theorem to_parameter (p : R × R) (hp : solves p) :
    ∃! K, swap K = K ∧ represents K p := by
  obtain ⟨v,⟨hv,he⟩,hun⟩ := e_root (E_cc ct)
  obtain ⟨K,hk⟩ := (mod_sum hv he (cu p)).mp (anti hp.1)
  refine ⟨K,⟨?_,?_⟩,?_⟩
  · apply mul_left_cancel₀ sum_ne
    have hh := congrArg swap hk
    rw [map_mul,ss,map_add,swap_log hv he,((solves_iff p).mp hp).2] at hh
    rw [← hk,← hh]
    ring
  · unfold represents
    rw [← hk,add_sub_cancel_right,he]
  · rintro L ⟨_,hl⟩
    have h := hun (s*L-u p) ⟨by simp,hl⟩
    apply mul_left_cancel₀ sum_ne
    rw [← hk,← h,sub_add_cancel]

end BarNatan
