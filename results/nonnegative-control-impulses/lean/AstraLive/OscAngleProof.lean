import AstraLive.OscAngles
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Complex.Angle

namespace NonnegativeControl
open InnerProductGeometry

private theorem arg_exp_small {z : ℂ} (hz : |z.im| < Real.pi) :
    (Complex.exp z).arg = z.im := by
  rw [Complex.arg_exp, toIocMod_eq_self]
  exact ⟨(abs_lt.mp hz).1, by linarith [(abs_lt.mp hz).2]⟩

private theorem arg_exp_le (z : ℂ) : |(Complex.exp z).arg| ≤ |z.im| := by
  rcases lt_or_ge |z.im| Real.pi with h | h
  · rw [arg_exp_small h]
  · exact (Complex.abs_arg_le_pi _).trans h

private theorem angle_rot (x : ℕ → ℂ) (z : ℂ) (i : ℕ) :
    angle (rot (Complex.exp z) x i) (rot (Complex.exp z) x (i+1)) =
      angle (x i * Complex.exp z) (x (i+1)) := by
  have hz := Complex.exp_ne_zero z
  rw [← Complex.angle_mul_right (pow_ne_zero (i+1) hz)]
  unfold rot
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hz), pow_succ, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ hz)]

private theorem telescope {x y : ℕ → ℂ} {M : ℕ} (hx : ∀ i, i ≤ M → x i ≠ 0)
    (h : ∀ i, y i + x i = x (i+1)) :
    arcSum x M ≤ Real.pi + arcSum y (M-1) := by
  cases M with
  | zero => simp [arcSum, Real.pi_pos.le]
  | succ m =>
    let a := fun i => angle (x i) (y i)
    have split (i) (hi : i ≤ m) :
        a i = angle (x i) (x (i+1)) + angle (x (i+1)) (y i) := by
      have he := angle_eq_angle_add_add_angle_add (y i) (hx i (by omega))
      rw [h, angle_comm (y i) (x i), angle_comm (y i) (x (i+1)), add_comm] at he
      exact he
    have hs : (∑ i ∈ Finset.range m, angle (x i) (x (i+1))) ≤
        ∑ i ∈ Finset.range m, ((a i - a (i+1)) + angle (y i) (y (i+1))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have ht : a (i+1) ≤ angle (x (i+1)) (y i) + angle (y i) (y (i+1)) :=
        angle_le_angle_add_angle _ _ _
      linarith [split i (Finset.mem_range.mp hi).le]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub'] at hs
    simp only [arcSum, Nat.add_sub_cancel, Finset.sum_range_succ]
    have ha : a 0 ≤ Real.pi := angle_le_pi _ _
    linarith [split m le_rfl, angle_nonneg (x (m+1)) (y m)]

theorem arc_step {x : ℕ → ℂ} {z w : ℂ} {M : ℕ} (hx : ∀ i, i ≤ M → x i ≠ 0)
    (hd : ∀ i, i < M → stepSeq (Complex.exp z) x i ≠ 0) :
    arcSum (rot (Complex.exp z) x) M ≤
      Real.pi + arcSum (rot (Complex.exp w) (stepSeq (Complex.exp z) x)) (M-1) +
        (M:ℝ) * |w.im - z.im| := by
  let g := rot (Complex.exp z) x
  let v := stepSeq (Complex.exp z) x
  let y := fun i => rot (Complex.exp z) v i * (Complex.exp z)⁻¹
  have hz := Complex.exp_ne_zero z
  have hg (i) (hi : i ≤ M) : g i ≠ 0 := div_ne_zero (hx i hi) (pow_ne_zero _ hz)
  have hy (i) : y i + g i = g (i+1) := by
    simp only [y, v, g, rot, stepSeq, pow_succ]
    field_simp
    ring
  have hc : angle (Complex.exp z) (Complex.exp w) ≤ |w.im - z.im| := by
    rw [Complex.angle_eq_abs_arg hz (Complex.exp_ne_zero w), ← Complex.exp_sub,
      abs_sub_comm]
    exact arg_exp_le (z-w)
  have hs : arcSum y (M-1) ≤
      ∑ i ∈ Finset.range (M-1), (angle (rot (Complex.exp w) v i)
        (rot (Complex.exp w) v (i+1)) + |w.im - z.im|) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hn : v i ≠ 0 := hd i (by have := Finset.mem_range.mp hi; omega)
    unfold y
    rw [Complex.angle_mul_right (inv_ne_zero hz), angle_rot, angle_rot, add_comm _ |w.im - z.im|]
    refine (angle_le_angle_add_angle _ (v i * Complex.exp w) _).trans ?_
    rw [Complex.angle_mul_left hn]
    exact add_le_add_left hc _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hcast : ((M-1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
  have hle := mul_le_mul_of_nonneg_right hcast (abs_nonneg (w.im - z.im))
  rw [add_assoc]
  apply (telescope hg hy).trans
  exact add_le_add_right (hs.trans (add_le_add_right hle _)) _

private theorem real_step (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℂ) (hz : |z.im| < Real.pi / 2) :
    angle ((a : ℂ) * Complex.exp z) (b : ℂ) =
      |z.im| + (if a*b < 0 then Real.pi - 2*|z.im| else 0) := by
  have he : angle (Complex.exp z) 1 = |z.im| := by
    rw [Complex.angle_one_right (Complex.exp_ne_zero _),
      arg_exp_small (by linarith [Real.pi_pos] : |z.im| < Real.pi)]
  rw [← Complex.real_smul, show (b : ℂ) = b • (1 : ℂ) by rw [Complex.real_smul, mul_one]]
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [angle_smul_left_of_neg _ _ ha, angle_smul_right_of_neg _ _ hb, angle_neg_neg,
      he, ite_eq_right (mul_pos_of_neg_of_neg ha hb).not_gt, add_zero]
  · rw [angle_smul_left_of_neg _ _ ha, angle_smul_right_of_pos _ _ hb, angle_neg_left,
      he, ite_eq_left (mul_neg_of_neg_of_pos ha hb)]
    ring
  · rw [angle_smul_left_of_pos _ _ ha, angle_smul_right_of_neg _ _ hb, angle_neg_right,
      he, ite_eq_left (mul_neg_of_pos_of_neg ha hb)]
    ring
  · rw [angle_smul_left_of_pos _ _ ha, angle_smul_right_of_pos _ _ hb,
      he, ite_eq_right (mul_pos ha hb).not_gt, add_zero]

theorem arc_real {x : ℕ → ℝ} {z : ℂ} {M : ℕ} (hx : ∀ i, i ≤ M → x i ≠ 0)
    (hz : |z.im| < Real.pi / 2) :
    arcSum (rot (Complex.exp z) (fun i => (x i : ℂ))) M =
      (M:ℝ) * |z.im| + (Real.pi - 2*|z.im|) *
        (((Finset.range M).filter (fun i => x i * x (i+1) < 0)).card : ℝ) := by
  calc
    _ = ∑ i ∈ Finset.range M,
        (|z.im| + (if x i * x (i+1) < 0 then Real.pi - 2*|z.im| else 0)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have ht := Finset.mem_range.mp hi
      rw [angle_rot]
      exact real_step _ _ (hx i ht.le) (hx _ ht) z hz
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (Real.pi - 2*|z.im|)]

end NonnegativeControl
