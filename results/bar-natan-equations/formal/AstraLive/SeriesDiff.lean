import AstraLive.SeriesBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace BarNatan
open MvPowerSeries

private lemma ps_diff (f : PowerSeries ℚ) {a b : R} (ha : cc a = 0) (hb : cc b = 0) :
    a - b ∣ PowerSeries.subst a f - PowerSeries.subst b f := by
  let X₀ : MvPowerSeries (Fin 2) ℚ := X 0
  let X₁ : MvPowerSeries (Fin 2) ℚ := X 1
  have hd : X₀ ∣ PowerSeries.subst (X₀+X₁) f - PowerSeries.subst X₁ f := by
    apply X_dvd_iff.mpr
    intro m hm
    have he : m = Finsupp.single 1 (m 1) := by
      ext i
      fin_cases i <;> simp [hm]
    rw [map_sub, PowerSeries.coeff_subst_X_zero_add_X_one, PowerSeries.coeff_subst_single,
        ite_eq_left he, hm]
    simp
  let g : Fin 2 → R := ![a-b,b]
  have hg : HasSubst g := hasSubst_of_constantCoeff_zero (by
    intro i
    fin_cases i <;> simp [g, show constantCoeff a = 0 from ha, show constantCoeff b = 0 from hb])
  let T : MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] R := substAlgHom hg
  have hmap (z : MvPowerSeries (Fin 2) ℚ) (hz : constantCoeff z = 0) :
      T (PowerSeries.subst z f) = PowerSeries.subst (T z) f :=
    by
      simp only [T, substAlgHom_apply, PowerSeries.subst_def]
      rw [subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hz).const hg f]
  have hm := map_dvd T hd
  have h0 : T X₀ = a-b := substAlgHom_X hg 0
  have h1 : T X₁ = b := substAlgHom_X hg 1
  rwa [map_sub, hmap _ (by simp [X₀,X₁]), hmap _ (by simp [X₁]), map_add,
       h0, h1, sub_add_cancel] at hm

@[simp] theorem E_cc {a : R} (ha : cc a = 0) : cc (E a) = 1 := by
  unfold E cc
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha]
  simp

theorem E_diff {a b : R} (ha : cc a = 0) (hb : cc b = 0) :
    ∃ w : R, cc w = 1/2 ∧ E a - E b = (a - b) * w := by
  let f : PowerSeries ℚ := PowerSeries.mk fun n => (Nat.factorial (n+2) : ℚ)⁻¹
  have he (z : R) (hz : cc z = 0) : E z = 1 + z * PowerSeries.subst z f := by
    have hf : (PowerSeries.mk fun n => (Nat.factorial (n+1) : ℚ)⁻¹) = 1 + PowerSeries.X * f := by
      ext n
      cases n <;> simp [f]
    have hh := PowerSeries.HasSubst.of_constantCoeff_zero hz
    unfold E
    rw [hf, PowerSeries.subst_add hh, PowerSeries.subst_mul hh, PowerSeries.subst_X hh,
        ← PowerSeries.coe_substAlgHom hh, map_one]
  obtain ⟨w,hw⟩ := ps_diff f ha hb
  refine ⟨PowerSeries.subst a f + b*w, ?_, ?_⟩
  · rw [map_add, map_mul, hb, zero_mul, add_zero]
    unfold cc
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha]
    norm_num [f, ← PowerSeries.coeff_zero_eq_constantCoeff, Nat.factorial]
  · rw [he _ ha, he _ hb, show PowerSeries.subst a f = _ from sub_eq_iff_eq_add.mp hw]
    ring

end BarNatan
