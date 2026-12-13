import PaperLib.MeasureTheory.Geometric.LogarithmicHausdorff.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith

/-! A cover estimate for trees with doubly exponentially shrinking separation.
No measurability of the coding function is required. -/
noncomputable section
open MeasureTheory PaperLib.MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Littlewood
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {B : Type*} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]

def uniformChoice (B : Type*) [Fintype B] [MeasurableSpace B] : Measure B :=
  (Nat.card B : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (uniformChoice B) := by
  constructor
  rw [uniformChoice, smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard,
    ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)

def draws (B : Type*) [Fintype B] [Nonempty B] [MeasurableSpace B] : Measure (ℕ → B) :=
  Measure.infinitePi fun _ => uniformChoice B

instance : IsProbabilityMeasure (draws B) := by unfold draws; infer_instance

lemma prefix_bound (d : ℕ) (hc : Fintype.card B = 2^d) (S : Set (ℕ → B))
    (a : ℕ → B) (k : ℕ) (h : ∀ b ∈ S, ∀ i < k, b i = a i) :
    draws B S ≤ (ENNReal.ofReal (((2:ℝ)^k)^d))⁻¹ := by
  let box := (Finset.range k : Set ℕ).pi fun i => ({a i} : Set B)
  have sub : S ⊆ box := fun b hb i hi => h b hb i (Finset.mem_range.mp hi)
  refine (measure_mono sub).trans (le_of_eq ?_)
  unfold draws box
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [uniformChoice, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    Nat.card_eq_fintype_card, hc, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const,
    Finset.card_range, ENNReal.inv_pow, ← pow_mul]
  rw [mul_comm d k, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.inv_pow]

lemma cost_estimate {d k : ℕ} {C r : ℝ} (_hC : 0 < C)
    (hr : 0 < r) (hs : r < Real.exp (-1))
    (hl : Real.exp (-(C * 2^k)) ≤ r) :
    (((2:ℝ)^k)^d)⁻¹ ≤ C^d * logGauge d r := by
  have hp : 0 < Real.log (1/r) := Real.log_pos ((one_lt_div hr).mpr
    (hs.trans (Real.exp_lt_one_iff.mpr (by norm_num))))
  have hlog : Real.log (1/r) ≤ C * 2^k := by
    rw [one_div, Real.log_inv]
    have he := Real.log_le_log (Real.exp_pos _) hl
    rw [Real.log_exp] at he
    linarith
  rw [logGauge_of_lt_exp_neg_one hr hs, Real.rpow_natCast, mul_one_div, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hp.le hlog _

lemma tree_positive (d : ℕ) (hd : 0 < d) (hc : Fintype.card B = 2^d)
    (f : (ℕ → B) → X) (E : Set X) (hf : ∀ a, f a ∈ E)
    (C : ℝ) (hC : 0 < C)
    (sep : ∀ a b k, a k ≠ b k → Real.exp (-(C * 2^k)) ≤ dist (f a) (f b)) :
    0 < gaugeHausdorffMeasure (logGauge d) E := by
  let c := ENNReal.ofReal (C^d)
  let δ := Real.exp (-1)/2
  have hδ : 0 < δ := by unfold δ; positivity
  have mass (U : Set X) (hu : Metric.ediam U ≤ ENNReal.ofReal δ) :
      draws B (f ⁻¹' U) ≤ c * gaugeWeight (logGauge d) (Metric.ediam U) := by
    let S := f ⁻¹' U
    change draws B S ≤ _
    rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h]
    let disagree (k : ℕ) := ∃ b ∈ S, b k ≠ a k
    classical
    by_cases ex : ∃ k, disagree k
    · let k := Nat.find ex
      obtain ⟨b,hb,hne⟩ := Nat.find_spec ex
      have small := prefix_bound d hc S a k (by
        intro b hb i hi
        exact of_not_not fun h => Nat.find_min ex hi ⟨b,hb,h⟩)
      have hneT := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
      have low : Real.exp (-(C * 2^k)) ≤ (Metric.ediam U).toReal := by
        apply (sep b a k hne).trans
        rw [← Metric.diam]
        exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hneT) hb ha
      have hpos := (Real.exp_pos _).trans_le low
      have hlt : (Metric.ediam U).toReal < Real.exp (-1) := by
        have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
        rw [ENNReal.toReal_ofReal hδ.le] at hu'
        exact hu'.trans_lt (half_lt_self (Real.exp_pos _))
      have h0 : Metric.ediam U ≠ 0 := by intro hz; simp [hz] at hpos
      rw [gaugeWeight_def, ite_eq_right h0, ite_eq_right hneT]
      apply small.trans
      unfold c
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal (cost_estimate hC hpos hlt low)
    · by_contra! hbig
      have hn : draws B S ≠ 0 := (lt_of_le_of_lt zero_le hbig).ne'
      obtain ⟨k,hk⟩ := ENNReal.exists_inv_nat_lt hn
      have hmass := prefix_bound d hc S a k (fun b hb i _ =>
        of_not_not fun h => ex ⟨i,b,hb,h⟩)
      apply (not_le.mpr hk) (hmass.trans ?_)
      rw [ENNReal.inv_le_inv, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow
        (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      have hk' : k ≤ (2^k)^d := (Nat.lt_two_pow_self (n := k)).le.trans
        (le_self_pow₀ (by exact Nat.one_le_pow _ _ (by decide)) hd.ne')
      exact_mod_cast hk'
  rw [gaugeHausdorffMeasure_eq_iSup_gaugeHausdorffContent]
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le δ hδ le_rfl)
  have lower : 1 ≤ c * gaugeHausdorffContent (logGauge (d : ℝ)) δ E := by
    rw [gaugeHausdorffContent_def]
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hC d)).ne'
    simp only [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
    refine le_iInf fun t => le_iInf fun cov => le_iInf fun hbound => ?_
    have all : (⋃ i, f ⁻¹' t i) = univ := eq_univ_of_forall fun a => by
      rw [← preimage_iUnion]; exact cov (hf a)
    rw [← measure_univ (μ := draws B), ← all, ← ENNReal.tsum_mul_left]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun i => mass _ (hbound i))
  exact pos_of_ne_zero fun h => by simp [h] at lower
end Littlewood
