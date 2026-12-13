module

public import Tafula.Envelope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Tafula
open Real MeasureTheory

theorem piece_scale {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) (i : ℕ) :
    t * piece x i ≤ piece (t*x) i ∧ piece (t*x) i ≤ t^16 * piece x i := by
  have xp : 0 < x := by linarith
  have tp : 0 < t := by linarith
  cases i with
  | zero =>
    simp only [piece, mul_pow]
    have : t ≤ t^3 := le_self_pow₀ ht (by decide : (3:ℕ) ≠ 0)
    constructor <;> gcongr
    norm_num
  | succ i =>
    have hq := q_one i
    have hl : t ≤ t^16 := le_self_pow₀ ht (by decide : (16:ℕ) ≠ 0)
    simp only [piece, mul_pow, mul_min_of_nonneg _ _ tp.le,
      mul_min_of_nonneg _ _ (show 0 ≤ t^16 by positivity)]
    constructor
    · apply min_le_min
      · exact le_of_eq (by ring)
      · rw [← mul_div_assoc]
        gcongr
    · apply min_le_min
      · rw [← mul_assoc, mul_comm _ t, mul_assoc]
        gcongr
      · exact le_of_eq (by ring)

theorem scale {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) :
    t ^ ((8:ℝ)⁻¹) * f x ≤ f (t*x) ∧ f (t*x) ≤ t^2 * f x := by
  have hx' := one_le_mul_of_one_le_of_one_le ht hx
  have tp : 0 < t := by linarith
  have p := f_pos hx
  have p' := f_pos hx'
  have rh : (t ^ ((8:ℝ)⁻¹)) ^ (8:ℕ) = t := by
    simpa using Real.rpow_inv_natCast_pow tp.le (by decide : (8:ℕ) ≠ 0)
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) p'.le (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, f_pow hx', f_pow hx, rh, mul_comm, ← le_div_iff₀ tp]
    apply ciSup_le
    intro i
    rw [le_div_iff₀ tp, mul_comm]
    exact (piece_scale hx ht i).1.trans (piece_bound hx' i)
  · apply (pow_le_pow_iff_left₀ p'.le (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, f_pow hx', f_pow hx, ← pow_mul]
    apply ciSup_le
    intro i
    apply (piece_scale hx ht i).2.trans
    exact mul_le_mul_of_nonneg_left (piece_bound hx i) (by positivity)

theorem f_mono : MonotoneOn f (Set.Ici 1) := by
  intro x hx y _ hxy
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h : 1 ≤ y / x := (one_le_div xp).mpr hxy
  have e := (scale hx h).1
  rw [div_mul_cancel₀ _ xp.ne'] at e
  exact le_trans (le_mul_of_one_le_left (f_pos hx).le
    (Real.one_le_rpow h (by norm_num))) e

theorem logarithm_bound {x : ℝ} (hx : 1 ≤ x) : x * log x ≤ 8 * f x ^ 3 := by
  have xp : 0 < x := by linarith
  have px := f_pos hx
  have h := Real.log_le_rpow_div xp.le (by norm_num : (0:ℝ) < 8⁻¹)
  have rh : (x ^ ((8:ℝ)⁻¹)) ^ (8:ℕ) = x := by
    simpa using Real.rpow_inv_natCast_pow xp.le (by decide : (8:ℕ) ≠ 0)
  have h' : x * x ^ ((8:ℝ)⁻¹) ≤ f x ^ 3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, rh, ← pow_mul, mul_comm (3:ℕ), pow_mul, f_pow hx]
    calc
      _ = (x^3)^3 := by ring
      _ ≤ _ := by gcongr; exact floor_bound hx
  calc
    _ ≤ x * (x^((8:ℝ)⁻¹) / 8⁻¹) := by gcongr
    _ = 8 * (x * x^((8:ℝ)⁻¹)) := by ring
    _ ≤ _ := by gcongr

theorem integrable {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun t => f t / t) volume 1 x := by
  have h : Set.uIcc 1 x ⊆ Set.Ici 1 := by
    rw [Set.uIcc_of_le hx]
    exact Set.Icc_subset_Ici_self
  have c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 x) := by
    apply continuousOn_id.inv₀
    intro t ht
    exact (lt_of_lt_of_le zero_lt_one (h ht : 1 ≤ t)).ne'
  simp_rw [div_eq_mul_inv]
  exact (f_mono.mono h).intervalIntegrable.mul_continuousOn c

theorem sandwich {t x : ℝ} (ht : 1 ≤ t) (htx : t ≤ x) :
    f x / x^2 * t ≤ f t / t ∧
    f t / t ≤ f x / x^((8:ℝ)⁻¹) * t ^ ((8:ℝ)⁻¹-1) := by
  have tp : 0 < t := by linarith
  have xp : 0 < x := tp.trans_le htx
  obtain ⟨l,u⟩ := scale ht ((one_le_div tp).mpr htx)
  rw [div_mul_cancel₀ _ tp.ne'] at l u
  rw [Real.div_rpow xp.le tp.le] at l
  rw [Real.rpow_sub_one tp.ne']
  constructor
  · field_simp at u ⊢
    linarith
  · have hx' := Real.rpow_pos_of_pos xp ((8:ℝ)⁻¹)
    have ht' := Real.rpow_pos_of_pos tp ((8:ℝ)⁻¹)
    field_simp at l ⊢
    linarith

theorem regularity {x : ℝ} (hx : 2 ≤ x) :
    f x / 4 ≤ (∫ t in (1:ℝ)..x, f t / t) ∧
    (∫ t in (1:ℝ)..x, f t / t) ≤ 8 * f x := by
  have hx' : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have fp := f_pos hx'
  have hI := integrable hx'
  have uh : Set.uIcc 1 x ⊆ Set.Ici 1 := by
    rw [Set.uIcc_of_le hx']
    exact Set.Icc_subset_Ici_self
  constructor
  · have hm : IntervalIntegrable (fun t => f x / x^2 * t) volume 1 x :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    apply le_trans _ (intervalIntegral.integral_mono_on hx' hm hI
      (fun t ht => (sandwich ht.1 ht.2).1))
    rw [intervalIntegral.integral_const_mul, integral_id]
    field_simp
    nlinarith [mul_nonneg fp.le (show 0 ≤ x^2 - 2 by nlinarith)]
  · have hm : IntervalIntegrable
        (fun t => f x / x^((8:ℝ)⁻¹) * t ^ ((8:ℝ)⁻¹-1)) volume 1 x := by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.mul
      apply continuousOn_id.rpow_const
      intro t ht
      exact Or.inl (lt_of_lt_of_le zero_lt_one (uh ht : 1 ≤ t)).ne'
    apply le_trans (intervalIntegral.integral_mono_on hx' hI hm
      (fun t ht => (sandwich ht.1 ht.2).2)) _
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 8⁻¹-1)),
      sub_add_cancel, Real.one_rpow]
    have h := Real.rpow_pos_of_pos xp ((8:ℝ)⁻¹)
    field_simp
    linarith

end Tafula
