import AstraLive.SeriesBase
import Mathlib.Tactic.FieldSimp

namespace BarNatan

noncomputable section

/-- Begin with one formal variable so substitution recovers the prescribed e. -/
private def factorialSeries : PowerSeries ℚ :=
  1 + PowerSeries.X * PowerSeries.mk (fun n => (Nat.factorial (n+1) : ℚ)⁻¹)

private lemma factorialSeries_coeff (n : ℕ) :
    PowerSeries.coeff n factorialSeries = (n.factorial : ℚ)⁻¹ := by
  cases n with
  | zero =>
    rw [factorialSeries, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one]
    simp
  | succ n =>
    rw [factorialSeries, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    simp

private lemma e_as_subst {z : R} (hz : cc z = 0) :
    e z = PowerSeries.subst z factorialSeries := by
  have h := PowerSeries.HasSubst.of_constantCoeff_zero hz
  have hone : PowerSeries.subst z (1 : PowerSeries ℚ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom h, map_one]
  rw [factorialSeries, PowerSeries.subst_add h, PowerSeries.subst_mul h, hone,
    PowerSeries.subst_X h]
  rfl

private lemma binomial_factorial (i j : ℕ) :
    ((i+j).choose i : ℚ) * ((i+j).factorial : ℚ)⁻¹ =
      (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have hn := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at hn
  have hi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hij : ((i+j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  exact_mod_cast hn

private lemma bivariate_exp :
    PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)
        factorialSeries =
    PowerSeries.subst (MvPowerSeries.X 0) factorialSeries *
      PowerSeries.subst (MvPowerSeries.X 1) factorialSeries := by
  apply MvPowerSeries.ext
  intro n
  rw [PowerSeries.coeff_subst_X_zero_add_X_one,
    PowerSeries.coeff_subst_X_zero_subst_mul_X_one]
  simp only [factorialSeries_coeff]
  exact binomial_factorial _ _

private lemma substitute_pair {v : Fin 2 → R} (hv : MvPowerSeries.HasSubst v)
    {z : MvPowerSeries (Fin 2) ℚ} (hz : PowerSeries.HasSubst z) :
    MvPowerSeries.subst v (PowerSeries.subst z factorialSeries) =
      PowerSeries.subst (MvPowerSeries.subst v z) factorialSeries :=
  MvPowerSeries.subst_comp_subst_apply hz.const hv factorialSeries

theorem e_add {a b : R} (ha : cc a = 0) (hb : cc b = 0) : e (a+b) = e a * e b := by
  let v : Fin 2 → R := fun i => if i = 0 then a else b
  have hv : MvPowerSeries.HasSubst v := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    change cc (v i) = 0
    unfold v
    split <;> assumption
  have hz (i : Fin 2) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) :=
    PowerSeries.HasSubst.X i
  have h := congrArg (MvPowerSeries.subst v) bivariate_exp
  rw [MvPowerSeries.subst_mul hv, substitute_pair hv ((hz 0).add (hz 1)),
    substitute_pair hv (hz 0), substitute_pair hv (hz 1), MvPowerSeries.subst_add hv,
    MvPowerSeries.subst_X hv, MvPowerSeries.subst_X hv] at h
  rw [e_as_subst (show cc (a+b) = 0 by rw [map_add, ha, hb, add_zero]),
    e_as_subst ha, e_as_subst hb]
  exact h

end
end BarNatan
