import AstraLive.Implicit
import AstraLive.SeriesVars
import AstraLive.ExpLaw
import Mathlib.Tactic.LinearCombination

namespace BarNatan
open MvPowerSeries
noncomputable section

theorem sx_ne : x ≠ 0 := by
  intro h
  have hh := congrArg (coeff (Finsupp.single false 1)) h
  simp [x,coeff_X] at hh

theorem sum_ne : s ≠ 0 := by
  intro h
  have hh := congrArg (coeff (Finsupp.single false 1)) h
  simp [s,x,y,coeff_X,Finsupp.single_eq_single_iff] at hh

theorem cancel_x_dvd {z : R} (hz : s ∣ x * z) : s ∣ z := by
  obtain ⟨w,hw⟩ := hz
  have hid : x ∣ y * w := by
    refine ⟨z-w,?_⟩
    rw [mul_sub, hw, s, add_mul, add_sub_cancel_left]
  have hdiv : x ∣ w := by
    apply X_dvd_iff.mpr
    intro m hm
    have h := X_dvd_iff.mp hid (Finsupp.single true 1 + m) (by simp [hm])
    rw [y,X,coeff_add_monomial_mul,one_mul] at h
    exact h
  obtain ⟨q,rfl⟩ := hdiv
  exact ⟨q, mul_left_cancel₀ sx_ne (hw.trans (by ring))⟩

theorem cc_unit {w : R} (hw : cc w ≠ 0) : IsUnit w :=
  isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hw)

theorem coord : ∃ F : R, cc F = 1/2 ∧ (1 - y * F) * E s = E x := by
  obtain ⟨v,hv,he⟩ := E_diff cs cx
  have hc := E_cc cs
  have hi := MvPowerSeries.inv_mul_cancel (E s) (by change cc (E s) ≠ 0; rw [hc]; exact one_ne_zero)
  rw [show s - x = y by unfold s; ring] at he
  refine ⟨v * (E s)⁻¹,?_,?_⟩
  · rw [map_mul,hv,show cc ((E s)⁻¹) = _ from constantCoeff_inv (E s)]
    change (1/2 : ℚ) * (cc (E s))⁻¹ = 1/2
    rw [hc,inv_one,mul_one]
  · rw [sub_mul, one_mul, mul_assoc y, mul_assoc v, hi, mul_one]
    linear_combination he

theorem cc_swap_eq (F : R) : cc (swap F) = cc F := by
  have h := swap_cc (a := F - C (cc F)) (by rw [map_sub,show cc (C _) = cc F from constantCoeff_C _,sub_self])
  rw [map_sub, show swap (C (cc F)) = C (cc F) by
    simp only [swap, substAlgHom_apply, subst_C],map_sub,
    show cc (C _) = cc F from constantCoeff_C _,sub_eq_zero] at h
  exact h

theorem exp_unique {a b : R} (ha : cc a = 0) (hb : cc b = 0) (h : e a = e b) : a = b := by
  obtain ⟨w,hw,he⟩ := e_diff ha hb
  rw [h, sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right
    (cc_unit (w := w) (by rw [hw]; exact one_ne_zero)).ne_zero)

theorem swap_log {v : R} (hv : cc v = 0) (he : e v = E t) : swap v = v - t := by
  apply exp_unique (swap_cc hv) (by simp [hv])
  rw [← swap_e hv, he, swap_E ct, st, sub_eq_add_neg,e_add hv (by simp), he]
  by_cases ht : t = 0
  · simp [ht,e]
  have h := e_add ct (show cc (-t) = 0 by simp)
  rw [add_neg_cancel, e, zero_mul, add_zero] at h
  rw [show e t = 1 + t * E t from rfl] at h
  apply mul_left_cancel₀ ht
  calc
    t * E (-t) = 1 - e (-t) := by unfold e; ring
    _ = _ := by linear_combination h

theorem mod_sum {v a : R} (hv : cc v = 0) (he : e v = E t) (ha : cc a = 0) :
    s ∣ e (-a) - E x ↔ s ∣ v + a := by
  obtain ⟨w, hw, hd⟩ := e_diff hv (show cc (-a) = 0 by simp [ha])
  obtain ⟨z, _, hz⟩ := E_diff ct cx
  have ht : t - x = s * (-half) := by
    unfold t s
    linear_combination x * half_add
  rw [he,sub_neg_eq_add] at hd
  rw [ht,mul_assoc] at hz
  have hx : s ∣ E t - E x := ⟨_,hz⟩
  have hu := cc_unit (w := w) (by rw [hw]; exact one_ne_zero)
  conv_rhs => rw [← hu.dvd_mul_right, ← hd]
  constructor
  · intro h
    have hh := dvd_sub hx h
    rwa [sub_sub_sub_cancel_right] at hh
  · intro h
    have hh := dvd_sub hx h
    rwa [sub_sub_sub_cancel_left] at hh

end
end BarNatan
