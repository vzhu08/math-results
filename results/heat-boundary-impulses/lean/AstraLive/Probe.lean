import AstraLive.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

private def area (q : ℕ → ℝ) (d : ℝ) : ℝ :=
  ∫ s in Icc (0 : ℝ) d, |poly q false s|

private lemma area_nonneg (q : ℕ → ℝ) (d : ℝ) : 0 ≤ area q d :=
  integral_nonneg fun _ => abs_nonneg _

private lemma poly_fin (q : ℕ → ℝ) (S : Finset ℕ) (hq : ∀ j ∉ S, q j = 0) (s : ℝ) :
    poly q false s = ∑ j ∈ S, q j * φ j s := by
  simp only [poly, Bool.false_eq_true, ite_false, one_mul]
  exact tsum_eq_sum (fun j hj => by rw [hq j hj, zero_mul])

private lemma cont_poly (q : ℕ → ℝ) (S : Finset ℕ) (hq : ∀ j ∉ S, q j = 0) :
    Continuous (poly q false) := by
  rw [funext (poly_fin q S hq)]
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma area_mono {q : ℕ → ℝ} (hq : Continuous (poly q false)) {d d' : ℝ}
    (hd : d ≤ d') : area q d ≤ area q d' := by
  apply setIntegral_mono_set hq.abs.integrableOn_Icc (Eventually.of_forall fun _ => abs_nonneg _)
  exact Eventually.of_forall fun _ hx => ⟨hx.1, hx.2.trans hd⟩

private def diff (q : ℕ → ℝ) (j : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  q k * (φ k t - φ j t)

private lemma diff_poly {q : ℕ → ℝ} (S : Finset ℕ) (hq : ∀ k ∉ S, q k = 0)
    (j : ℕ) (t s : ℝ) :
    poly (diff q j t) false s = poly q false (s + t) - φ j t * poly q false s := by
  rw [poly_fin q S hq, poly_fin q S hq, poly_fin (diff q j t) S (by
    intro k hk
    simp [diff, hq k hk]), Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [diff, φ, mul_add, Real.exp_add]
  ring

private lemma area_diff {q : ℕ → ℝ} (S : Finset ℕ) (hq : ∀ k ∉ S, q k = 0)
    (j : ℕ) {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    area (diff q j t) d ≤ (1 + φ j t) * area q (d + t) := by
  have h := cont_poly q S hq
  have hc : Continuous (fun s => |poly q false (s + t)|) :=
    (h.comp (continuous_id.add continuous_const)).abs
  have hp : 0 < φ j t := Real.exp_pos _
  have hp' : Continuous (fun s => φ j t * |poly q false s|) :=
    continuous_const.mul h.abs
  have hs : (∫ s in Icc (0 : ℝ) d, |poly q false (s + t)|) ≤ area q (d + t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_comp_add_right (fun s => |poly q false s|) t,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_mono_set h.abs.integrableOn_Icc (Eventually.of_forall fun _ => abs_nonneg _)
    exact Eventually.of_forall fun _ hx => ⟨le_trans (by linarith) hx.1, hx.2⟩
  calc
    _ ≤ ∫ s in Icc (0 : ℝ) d, |poly q false (s + t)| + φ j t * |poly q false s| := by
      apply setIntegral_mono_on ((cont_poly _ S (by
        intro k hk
        simp [diff, hq k hk])).abs.integrableOn_Icc) (hc.add hp').integrableOn_Icc
        measurableSet_Icc
      intro s _
      rw [diff_poly S hq]
      simpa only [Pi.add_apply, sub_zero, zero_sub, abs_mul, abs_neg, abs_of_pos hp] using
        abs_sub_le (poly q false (s+t)) 0 (φ j t * poly q false s)
    _ ≤ _ := by
      rw [integral_add hc.integrableOn_Icc hp'.integrableOn_Icc, integral_const_mul,
        add_mul, one_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_left (area_mono h (by linarith)) hp.le)

private lemma one_mode {q : ℕ → ℝ} {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ k ∉ ({n} : Finset ℕ), q k = 0) :
    a * |q n| ≤ Real.exp (rate n * a) * area q a := by
  have hc := cont_poly q {n} hq
  have he : 0 < Real.exp (rate n * a) := Real.exp_pos _
  have key : (∫ _s in Icc (0 : ℝ) a, |q n|) ≤
      ∫ s in Icc (0 : ℝ) a, Real.exp (rate n * a) * |poly q false s| := by
    apply setIntegral_mono_on continuous_const.integrableOn_Icc
      (continuous_const.mul hc.abs).integrableOn_Icc measurableSet_Icc
    intro s hs
    rw [Pi.mul_apply, poly_fin q {n} hq, Finset.sum_singleton, abs_mul, abs_of_pos (show 0 < φ n s from
      Real.exp_pos _), mul_left_comm, φ, ← Real.exp_add]
    apply le_mul_of_one_le_right (abs_nonneg _)
    apply Real.one_le_exp_iff.mpr
    have hn : 0 ≤ rate n := sq_nonneg _
    nlinarith [hs.2]
  rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left ha,
    smul_eq_mul, integral_const_mul] at key
  exact key

-- Eliminate the unwanted frequencies by translation, spending t j units of time.
private lemma finite_probe {a : ℝ} (ha : 0 < a) (n : ℕ) (t L : ℕ → ℝ)
    (ht : ∀ j, 0 ≤ t j)
    (S : Finset ℕ)
    (hL : ∀ j ∈ S, 1 + φ j (t j) ≤
      Real.exp (rate n * t j + L j) * |φ n (t j) - φ j (t j)|)
    (q : ℕ → ℝ) (hq : ∀ k ∉ insert n S, q k = 0) :
    a * |q n| ≤ Real.exp (rate n * (a + ∑ j ∈ S, t j) + ∑ j ∈ S, L j) *
      area q (a + ∑ j ∈ S, t j) := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    exact one_mode ha.le hq
  | @insert j S hj ih =>
    have hjL := hL j (Finset.mem_insert_self _ _)
    have hjp : 0 < φ j (t j) := Real.exp_pos _
    have hgap : 0 < |φ n (t j) - φ j (t j)| := by
      by_contra! h
      exact (show 0 < 1 + φ j (t j) by positivity).not_ge
        (hjL.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h))
    have hs : ∀ k ∉ insert n S, diff q j (t j) k = 0 := by
      intro k hk
      by_cases hk' : k = j
      · simp [diff, hk']
      · have hkq : q k = 0 := hq k (by simpa [Finset.mem_insert, hk'] using hk)
        simp [diff, hkq]
    have H := ih (fun k hk => hL k (Finset.mem_insert_of_mem hk)) _ hs
    let d := a + ∑ k ∈ S, t k
    have hd : 0 ≤ d := add_nonneg ha.le (Finset.sum_nonneg fun k _ => ht k)
    have A := area_diff _ hq j hd (ht j)
    have A' := A.trans (mul_le_mul_of_nonneg_right hjL (area_nonneg q _))
    have G := H.trans (mul_le_mul_of_nonneg_left A' (Real.exp_pos _).le)
    simp only [diff, abs_mul] at G
    rw [Finset.sum_insert hj, Finset.sum_insert hj, show a + (t j + ∑ k ∈ S, t k) = d + t j by
      dsimp [d]; ring]
    apply le_of_mul_le_mul_right _ hgap
    change a * (|q n| * _) ≤ Real.exp (rate n * d + ∑ k ∈ S, L k) * _ at G
    rw [show rate n * (d + t j) + (L j + ∑ k ∈ S, L k) =
      (rate n * d + ∑ k ∈ S, L k) + (rate n * t j + L j) by ring, Real.exp_add]
    convert G using 1 <;> ring

private lemma shift_ratio {u v L : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 2 ≤ L * (Real.exp |u - v| - 1)) :
    1 + Real.exp (-v) ≤ Real.exp (u + L) * |Real.exp (-u) - Real.exp (-v)| := by
  have e : Real.exp u * |Real.exp (-u) - Real.exp (-v)| = |1 - Real.exp (u - v)| := by
    conv => lhs; lhs; rw [← abs_of_pos (Real.exp_pos u)]
    rw [← abs_mul, mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ← sub_eq_add_neg]
  rw [Real.exp_add, mul_comm (Real.exp u), mul_assoc, e]
  have h' : Real.exp |u - v| + 1 ≤ Real.exp L * (Real.exp |u - v| - 1) := by
    have hx : 0 ≤ Real.exp |u - v| - 1 :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp L) hx]
  rcases le_total v u with huv | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h'
    have H := Real.one_le_exp_iff.mpr (sub_nonneg.mpr huv)
    rw [abs_of_nonpos (sub_nonpos.mpr H), neg_sub]
    exact le_trans (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)]) h'
  · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at h'
    have H := Real.exp_le_one_iff.mpr (sub_nonpos.mpr huv)
    rw [abs_of_nonneg (sub_nonneg.mpr H)]
    apply le_of_mul_le_mul_right _ (Real.exp_pos (v-u))
    rw [add_mul, one_mul, mul_assoc (Real.exp L), sub_mul, one_mul, ← Real.exp_add,
      ← Real.exp_add, show u-v+(v-u)=0 by ring, Real.exp_zero,
      show -v+(v-u) = -u by ring]
    exact le_trans (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]) h'

private lemma rate_lower (n : ℕ) : (n : ℝ)^2 ≤ rate n := by
  unfold rate
  rw [mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [Real.two_le_pi])

private lemma rate_gap {n j : ℕ} (hne : n ≠ j) : (n : ℝ) ≤ |rate n - rate j| := by
  have G (k l : ℕ) (h : l < k) : (k : ℝ) ≤ rate k - rate l := by
    have hkl : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    have hk : (k : ℝ) ≤ (k : ℝ)^2 - (l : ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkl) (show 0 ≤ (k : ℝ) + l by positivity)]
    unfold rate
    rw [mul_pow, mul_pow, ← sub_mul]
    exact hk.trans (le_mul_of_one_le_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by nlinarith [Real.two_le_pi]))
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact le_trans (Nat.cast_le.mpr h.le) ((G j n h).trans (le_abs_self _))
  exact (G n j h).trans (le_abs_self _)

private lemma far_gap {n j : ℕ} (hj : 2*n < j) :
    (j : ℝ)^2 ≤ |rate n - rate j| := by
  have hj' : 2*(n : ℝ) ≤ j := by exact_mod_cast hj.le
  rw [abs_sub_comm]
  apply le_trans _ (le_abs_self _)
  unfold rate
  rw [mul_pow, mul_pow, ← sub_mul]
  have h : 4 * (n : ℝ)^2 ≤ (j : ℝ)^2 := by
    nlinarith [sq_le_sq₀ (show 0 ≤ 2*(n : ℝ) by positivity) (Nat.cast_nonneg j (α := ℝ)) |>.mpr hj']
  have hπ : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  exact le_trans (b := ((j : ℝ)^2 - (n : ℝ)^2) * 4) (by nlinarith)
    (mul_le_mul_of_nonneg_left hπ (by nlinarith))

private def tailTime (j : ℕ) : ℝ := 1 / (j : ℝ) ^ (3 / 2 : ℝ)
private def tailLoss (j : ℕ) : ℝ := 1 / (j : ℝ) ^ 2

private lemma time_nonneg (j : ℕ) : 0 ≤ tailTime j := by unfold tailTime; positivity
private lemma loss_nonneg (j : ℕ) : 0 ≤ tailLoss j := by unfold tailLoss; positivity
private lemma time_sum : Summable tailTime :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)
private lemma loss_sum : Summable tailLoss :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

private def shiftTime (a : ℝ) (n j : ℕ) : ℝ :=
  if j ≤ 2*n then a / n else a * tailTime j

private def shiftLoss (a : ℝ) (n j : ℕ) : ℝ :=
  if j ≤ 2*n then 2 / a else (2 * (4/a)^4) * tailLoss j

private lemma shift_nonneg {a : ℝ} (ha : 0 < a) (n j : ℕ) : 0 ≤ shiftTime a n j := by
  unfold shiftTime
  split
  · positivity
  · exact mul_nonneg ha.le (time_nonneg j)

private lemma exp_four {x : ℝ} (hx : 0 ≤ x) : (x/4)^4 ≤ Real.exp x - 1 := by
  have hh : 0 ≤ x/4 := by positivity
  have h : (x/4 + 1)^4 ≤ Real.exp x := by
    have e := pow_le_pow_left₀ (by positivity : 0 ≤ x/4 + 1) (Real.add_one_le_exp (x/4)) 4
    rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (x/4) = x by norm_num; ring] at e
    exact e
  nlinarith [sq_nonneg (x/4), pow_nonneg hh 3]

private lemma far_shift {a : ℝ} (ha : 0 < a) {n j : ℕ} (hj : 2*n < j) :
    2 ≤ (2 * (4/a)^4 * tailLoss j) *
      (Real.exp (|rate n - rate j| * (a * tailTime j)) - 1) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hj
  have hmul : (j : ℝ)^2 * (a * tailTime j) = a * Real.sqrt j := by
    unfold tailTime
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hj', Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hs : 0 < Real.sqrt j := Real.sqrt_pos.mpr hj'
    field_simp
    rw [Real.sq_sqrt hj'.le]
  have hle := mul_le_mul_of_nonneg_right (far_gap hj) (mul_nonneg ha.le (time_nonneg j))
  rw [hmul] at hle
  have hpow : (Real.sqrt (j : ℝ))^4 = (j : ℝ)^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hj'.le]
  calc
    2 = (2 * (4/a)^4 * tailLoss j) * (a * Real.sqrt j / 4)^4 := by
      unfold tailLoss
      rw [div_pow, div_pow, mul_pow, hpow]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (loss_nonneg j))
      exact (exp_four (by positivity : 0 ≤ a * Real.sqrt j)).trans
        (sub_le_sub (Real.exp_le_exp.mpr hle) le_rfl)

private lemma shift_estimate {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    {j : ℕ} (hj : j ≠ n) :
    1 + φ j (shiftTime a n j) ≤ Real.exp (rate n * shiftTime a n j + shiftLoss a n j) *
      |φ n (shiftTime a n j) - φ j (shiftTime a n j)| := by
  have ht := shift_nonneg ha n j
  unfold φ
  rw [neg_mul, neg_mul]
  apply shift_ratio (mul_nonneg (sq_nonneg _) ht) (mul_nonneg (sq_nonneg _) ht)
  rw [← sub_mul, abs_mul, abs_of_nonneg ht]
  unfold shiftLoss shiftTime
  split
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hle := mul_le_mul_of_nonneg_right (rate_gap hj.symm) (show 0 ≤ a/(n : ℝ) by positivity)
    rw [mul_div_cancel₀ _ hn'.ne'] at hle
    calc
      2 = 2/a * a := (div_mul_cancel₀ 2 ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hle.trans (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))) (by positivity)
  · exact far_shift ha (by omega)

private lemma short_card (n : ℕ) (hn : 0 < n) (S : Finset ℕ) :
    (((S.filter (fun j => j ≤ 2*n)).card : ℕ) : ℝ) ≤ 3*(n : ℝ) := by
  have hs : S.filter (fun j => j ≤ 2*n) ⊆ Finset.range (2*n+1) := by
    intro j hj
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
  have h := Finset.card_le_card hs
  rw [Finset.card_range] at h
  exact_mod_cast h.trans (show 2*n+1 ≤ 3*n by omega)

private def budget : ℝ := 4 + ∑' j, tailTime j

private lemma budget_pos : 0 < budget := by
  have : 0 ≤ ∑' j, tailTime j := tsum_nonneg time_nonneg
  unfold budget
  positivity

private lemma time_total {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    a + ∑ j ∈ S, shiftTime a n j ≤ a * budget := by
  unfold shiftTime budget
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have ht := mul_le_mul_of_nonneg_left
    (time_sum.sum_le_tsum (S.filter (fun j => ¬ j ≤ 2*n)) (fun j _ => time_nonneg j)) ha.le
  have hc := mul_le_mul_of_nonneg_right (short_card n hn S) (show 0 ≤ a/(n : ℝ) by positivity)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [mul_assoc, mul_div_cancel₀ _ hn'.ne'] at hc
  linarith

private def overhead (a : ℝ) : ℝ := (2 * (4/a)^4) * ∑' j, tailLoss j

private lemma loss_total {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    ∑ j ∈ S, shiftLoss a n j ≤ (6/a)*n + overhead a := by
  unfold shiftLoss overhead
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_left
    (loss_sum.sum_le_tsum _ (fun j _ => loss_nonneg j)) (by positivity))
  have hc := mul_le_mul_of_nonneg_right (short_card n hn S) (show 0 ≤ 2/a by positivity)
  exact hc.trans_eq (by ring)

private def price (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (rate n * (a * budget) + ((6/a)*n + overhead a)) / a

private lemma price_le {a d : ℝ} (ha : 0 < a) (hd : a * budget ≤ d)
    (q : ℕ → ℝ) (hq : (Function.support q).Finite) (h0 : q 0 = 0) (n : ℕ) :
    |q n| ≤ price a n * area q d := by
  have p : 0 ≤ rate n := sq_nonneg _
  have p' : 0 ≤ area q d := area_nonneg q d
  rcases n.eq_zero_or_pos with hn | hn
  · rw [hn, h0, abs_zero]
    unfold price
    positivity
  classical
  let S := hq.toFinset.erase n
  have hs : ∀ k ∉ insert n S, q k = 0 := by
    intro k hk
    by_contra! h
    have hk' : k ≠ n := fun hk' => hk (by simp [hk'])
    exact hk (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hk', hq.mem_toFinset.mpr (show k ∈ Function.support q from h)⟩))
  have H := finite_probe ha n (shiftTime a n) (shiftLoss a n) (shift_nonneg ha n) S
    (fun _ hj => shift_estimate ha hn (Finset.mem_erase.mp hj).1) q hs
  unfold price
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm |q n|]
  apply H.trans
  exact mul_le_mul (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left
    (time_total ha hn S) p) (loss_total ha hn S)))
    (area_mono (cont_poly q _ hs) ((time_total ha hn S).trans hd))
    (area_nonneg q _) (Real.exp_pos _).le

private lemma absorb_linear (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    K * n ≤ δ * rate n + K ^ 2 / (4 * δ) := by
  have h : K * n ≤ δ * (n : ℝ)^2 + K ^ 2 / (4 * δ) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*δ*(n : ℝ) - K)]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (rate_lower n) hδ.le) le_rfl)

private lemma damped_price {a e : ℝ} (ha : 0 < a) (he : a * budget < e) :
    Summable (fun n : ℕ => price a n * φ n e) := by
  let K := 6/a + 1
  let δ := e - a * budget
  let C := overhead a + K^2 / (4*δ)
  apply Summable.of_nonneg_of_le _ _ (Real.summable_exp_neg_nat.mul_left (Real.exp C / a))
  · intro n
    unfold price φ
    positivity
  intro n
  unfold price φ
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div (Real.exp C), ← Real.exp_add, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ ha.le
  apply Real.exp_le_exp.mpr
  have h := absorb_linear K (show 0 < δ from sub_pos.mpr he) n
  dsimp [C, K, δ] at *
  linarith

private def pool (d : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ a : ℝ, 0 < a ∧ a * budget ≤ d ∧ x = price a n}

private lemma pool_small {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ a * budget ≤ d ∧ a * budget < e := by
  let t := min d (e/2)
  have ht : 0 < t := lt_min hd (by positivity)
  refine ⟨t / budget, div_pos ht budget_pos, ?_⟩
  rw [div_mul_cancel₀ _ budget_pos.ne']
  exact ⟨min_le_left _ _, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

private lemma pool_lb (d : ℝ) (n : ℕ) : 0 ∈ lowerBounds (pool d n) := by
  rintro x ⟨a, ha, -, rfl⟩
  unfold price
  positivity

-- The infimum is taken separately for every coefficient. Thus the available
-- time d is fixed, while the damping time in Bound can be arbitrarily small.
theorem probe_bound (d : ℝ) (hd : 0 < d) :
    ∃ B : ℕ → ℝ, Bound B ∧
      ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
        ∀ n : ℕ, |q n| ≤ B n * ∫ s in Icc (0 : ℝ) d, |poly q false s| := by
  obtain ⟨a, ha, had, -⟩ := pool_small hd hd
  have hne (n : ℕ) : (pool d n).Nonempty := ⟨price a n, a, ha, had, rfl⟩
  have hnn (n : ℕ) : 0 ≤ sInf (pool d n) := le_csInf (hne n) (fun _ h => pool_lb d n h)
  refine ⟨fun n => sInf (pool d n), ⟨hnn, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨u, hu, hud, hue⟩ := pool_small hd he
    apply Summable.of_nonneg_of_le _ _ (damped_price hu hue)
    · intro n
      exact mul_nonneg (hnn n) (Real.exp_pos _).le
    intro n
    exact mul_le_mul_of_nonneg_right
      (csInf_le ⟨0, pool_lb d n⟩ ⟨u, hu, hud, rfl⟩) (Real.exp_pos _).le
  intro q hq h0 n
  change |q n| ≤ sInf (pool d n) * area q d
  rcases (area_nonneg q d).eq_or_lt with h | h
  · simpa only [← h, mul_zero] using price_le ha had q hq h0 n
  rw [← div_le_iff₀ h]
  apply le_csInf (hne n)
  rintro _ ⟨u, hu, hud, rfl⟩
  exact (div_le_iff₀ h).mpr (price_le hu hud q hq h0 n)

end HeatBoundary
