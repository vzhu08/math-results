import Littlewood.Family
import Littlewood.Descent
import Littlewood.Mass

/-! The logarithmic Hausdorff dimension is infinite over each fixed odd finite field. -/
open MeasureTheory LaurentSeries PaperLib.MeasureTheory FiniteField
open scoped ENNReal
noncomputable section
namespace Littlewood

variable {K : Type*} [Field K] [Fintype K]

theorem positive (ho : Odd (Fintype.card K)) (d : ℕ) (hd : 0 < d) :
    0 < gaugeHausdorffMeasure (logGauge d) (tAdicExceptionalSet K) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact (Nat.Prime p) := ⟨(FiniteField.card K p).choose_spec.1⟩
  let L := FiniteField.Extension K p (d+1)
  let : Fintype L := Fintype.ofFinite _
  have he : Module.finrank K L = d+1 := finrank_extension K p (d+1)
  have hL : Odd (Fintype.card L) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L)]
    exact ho.pow
  obtain ⟨f, inj, inv⟩ := spread d ho he
  let v (b : ℕ → Fin d → Bool) : LaiSprangParams L := fun k => f (b k)
  choose x hx using fun b => descend_series (K := K) (v b) (fun k => inv (b k))
  have hk : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  refine tree_positive d hd (by simp) x _ ?_
    ((Fintype.card L : ℝ) * Real.log (Fintype.card K))
    (mul_pos (by positivity) (Real.log_pos hk)) ?_
  · intro b
    apply mark_descent (hx b)
    exact lt_of_lt_of_le (by positivity)
      (zpow_neg_two_mul_card_sub_one_le_tAdicMark_laiSprangSeries hL (v b))
  · intro a b k hab
    exact apart hL (hx a) (hx b) k (fun h => hab (inj h))

theorem infinite_measure (ho : Odd (Fintype.card K)) {s : ℝ} (hs : 0 < s) :
    gaugeHausdorffMeasure (logGauge s) (tAdicExceptionalSet K) = ⊤ := by
  obtain ⟨d, hd⟩ := exists_nat_gt s
  exact gaugeHausdorffMeasure_logGauge_eq_top_of_lt hs hd
    (positive ho d (by exact_mod_cast hs.trans hd))

theorem infinite_dimension (ho : Odd (Fintype.card K)) :
    logHausdorffDim (tAdicExceptionalSet K) = ⊤ := by
  by_contra h
  let D := logHausdorffDim (tAdicExceptionalSet K)
  obtain ⟨d, hd⟩ := exists_nat_gt D.toReal
  have hp : 0 < d := by exact_mod_cast (ENNReal.toReal_nonneg.trans_lt hd)
  have hull := ofReal_le_logHausdorffDim_of_ne_zero (positive ho d hp).ne'
  have contra := ENNReal.toReal_mono h hull
  rw [ENNReal.toReal_ofReal (by positivity)] at contra
  exact hd.not_ge contra
end Littlewood
