import AstraLive.SeriesVars
import AstraLive.SeriesDiff

namespace BarNatan
open MvPowerSeries

private lemma s_nonzero : s ≠ 0 := by
  intro h
  have he := congrArg (coeff (Finsupp.single false 1)) h
  simp [s,x,y,coeff_X,Finsupp.single_eq_single_iff] at he

private lemma y_nonzero : y ≠ 0 := by
  intro h
  have he := congrArg (coeff (Finsupp.single true 1)) h
  simp [y,coeff_X] at he

private lemma unit_E {a : R} (ha : cc a = 0) : IsUnit (E a) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  change IsUnit (cc (E a))
  rw [E_cc ha]
  exact isUnit_one

private lemma E_zero : E 0 = 1 := by
  unfold E
  rw [PowerSeries.subst_def,show (fun _ : Unit => (0:R)) = 0 from rfl,
    MvPowerSeries.subst_zero_eq_C_constantCoeff]
  have he : PowerSeries.constantCoeff
      (PowerSeries.mk fun n => (Nat.factorial (n+1) : ℚ)⁻¹) = 1 := by simp
  change MvPowerSeries.map (algebraMap ℚ ℚ) (C (PowerSeries.constantCoeff
    (PowerSeries.mk fun n => (Nat.factorial (n+1) : ℚ)⁻¹))) = (1:R)
  rw [he,map_one,map_one]

private lemma E_at_s : ∃ w : R, E s = 1+s*w := by
  obtain ⟨w,_,he⟩ := E_diff cs (map_zero cc)
  rw [E_zero,sub_zero] at he
  exact ⟨w,(sub_eq_iff_eq_add.mp he).trans (add_comm _ _)⟩

private lemma decompose (p : R × R) : u p = s * p.1 + y * (p.2 - p.1) := by
  unfold u s
  ring

theorem q_of_r4 {p : R × R} {F : R} (hF : (1 - y * F) * E s = E x) (hp : r4 p) :
    (p.2-p.1) * E (-u p) = F := by
  unfold r4 at hp
  have he := (unit_E cs).mul_left_inj.mp (hp.trans hF.symm)
  rw [mul_assoc y] at he
  exact mul_left_cancel₀ y_nonzero (sub_right_inj.mp he)

/-- Reduce the antidiagonal condition to division by s for the first coordinate. -/
private lemma reduce {F a q : R} (hF : (1-y*F)*E s = E x)
    (ha : cc a = 0) (hq : q*E (-a) = F) :
    s ∣ e (-a) - E x ↔ s ∣ a-y*q := by
  obtain ⟨w,hw⟩ := E_at_s
  have he : e (-a) - E x = -((a-y*q)*E (-a)) - s*((1-y*F)*w) := by
    unfold e
    rw [← hF,hw,← hq]
    ring
  have hu := unit_E (a := -a) (by rw [map_neg,ha,neg_zero])
  rw [he]
  constructor
  · intro h
    apply hu.dvd_mul_right.mp
    have he' := dvd_add h (dvd_mul_right s ((1-y*F)*w))
    rw [sub_add_cancel,dvd_neg] at he'
    exact he'
  · intro h
    exact dvd_sub (dvd_neg.mpr (hu.dvd_mul_right.mpr h)) (dvd_mul_right _ _)

theorem anti {p : R × R} (hp : r4 p) : s ∣ e (-u p) - E x := by
  have he : (1-y*((p.2-p.1)*E (-u p)))*E s = E x := by
    rw [← mul_assoc y]
    exact hp
  apply (reduce he (cu p) (q := p.2-p.1) rfl).mpr
  rw [decompose,add_sub_cancel_right]
  exact dvd_mul_right _ _

theorem recover {F a : R} (hF : (1 - y * F) * E s = E x) (ha : cc a = 0)
    (hd : s ∣ e (-a) - E x) : ∃! p : R × R, r4 p ∧ u p = a := by
  have ha' : cc (-a) = 0 := by rw [map_neg,ha,neg_zero]
  let q := F * (E (-a))⁻¹
  have hq : q * E (-a) = F := by
    have hn : cc (E (-a)) ≠ 0 := by rw [E_cc ha']; exact one_ne_zero
    unfold q
    rw [mul_assoc,MvPowerSeries.inv_mul_cancel _ hn,mul_one]
  obtain ⟨z,hz⟩ := (reduce hF ha hq).mp hd
  have hu : u (z,z+q) = a := by
    rw [decompose]
    change s*z + y*(z+q-z) = a
    rw [add_sub_cancel_left,← hz,sub_add_cancel]
  refine ⟨(z,z+q),⟨?_,hu⟩,?_⟩
  · unfold r4
    rw [hu]
    change (1-y*(z+q-z)*E (-a))*E s = E x
    rw [add_sub_cancel_left,mul_assoc y,hq]
    exact hF
  · rintro p ⟨hp,hpa⟩
    have he := q_of_r4 hF hp
    rw [hpa] at he
    have hdif := (unit_E ha').mul_left_inj.mp (he.trans hq.symm)
    have hp1 : p.1 = z := by
      apply mul_left_cancel₀ s_nonzero
      rw [← hz,← hpa,← hdif,decompose,add_sub_cancel_right]
    apply Prod.ext hp1
    change p.2 = z+q
    rw [sub_eq_iff_eq_add.mp hdif,hp1,add_comm]

end BarNatan
