import AstraLive.OscAngles
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace NonnegativeControl
open InnerProductGeometry Polynomial

private theorem arc_mul (u v : ℕ → ℂ) (M : ℕ)
    (hu : ∀ i, i ≤ M → u i ≠ 0) (hv : ∀ i, i ≤ M → v i ≠ 0) :
    arcSum (fun i => u i * v i) M ≤ arcSum u M + arcSum v M := by
  unfold arcSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Finset.mem_range.mp hi
  refine (angle_le_angle_add_angle _ (u (i+1) * v i) _).trans ?_
  rw [Complex.angle_mul_right (hv i h.le), Complex.angle_mul_left (hu _ h)]

private theorem linear_arc (z : ℂ) (x : ℕ → ℝ) (hx : Monotone x) (M : ℕ)
    (hn : ∀ i, i ≤ M → (x i : ℂ) - z ≠ 0) :
    arcSum (fun i => (x i : ℂ) - z) M ≤ Real.pi := by
  let g := fun i => (x i : ℂ) - z
  let a := fun i => angle (g i) 1
  have hstep (i : ℕ) (hi : i < M) : angle (g i) (g (i+1)) = a i - a (i+1) := by
    rcases (hx (Nat.le_succ i)).eq_or_lt with he | he
    · have he' : g i = g (i+1) := by unfold g; rw [he]
      unfold a
      rw [← he', sub_self, angle_self (hn i hi.le)]
    · have hp := sub_pos.mpr he
      have hv : (x (i+1) - x i) • (1 : ℂ) ≠ 0 := smul_ne_zero hp.ne' one_ne_zero
      have heq : g i + (x (i+1) - x i) • (1 : ℂ) = g (i+1) := by
        simp only [g, Complex.real_smul, Complex.ofReal_sub, mul_one]
        ring
      have hs := angle_eq_angle_add_add_angle_add (g i) hv
      rw [heq, angle_smul_right_of_pos _ _ hp, angle_smul_left_of_pos _ _ hp,
        angle_comm 1] at hs
      exact eq_sub_of_add_eq hs.symm
  calc
    _ = ∑ i ∈ Finset.range M, (a i - a (i+1)) :=
      Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.mp hi)
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      exact (sub_le_self _ (angle_nonneg _ _)).trans (angle_le_pi _ _)

theorem poly_arc (P : Polynomial ℂ) (x : ℕ → ℝ) (hx : Monotone x) (M : ℕ)
    (hn : ∀ i, i ≤ M → P.eval (x i : ℂ) ≠ 0) :
    arcSum (fun i => P.eval (x i : ℂ)) M ≤ (P.natDegree : ℝ)*Real.pi := by
  generalize hdeg : P.natDegree = d
  induction d generalizing P with
  | zero =>
    have hc := eq_C_of_natDegree_eq_zero hdeg
    have h0 := hn 0 (Nat.zero_le _)
    rw [hc, eval_C] at h0
    rw [hc]
    simp [arcSum, angle_self h0]
  | succ d ih =>
    have hP : P ≠ 0 := by
      intro he
      simpa [he] using hn 0 (Nat.zero_le _)
    obtain ⟨z, hz⟩ := Complex.exists_root (f := P) (by
      rw [degree_eq_natDegree hP, hdeg]
      positivity)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr hz
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    rw [natDegree_mul (X_sub_C_ne_zero _) hQ, natDegree_X_sub_C] at hdeg
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hn ⊢
    have hz' (i) (hi : i ≤ M) := left_ne_zero_of_mul (hn i hi)
    have hQ' (i) (hi : i ≤ M) := right_ne_zero_of_mul (hn i hi)
    refine (arc_mul _ _ M hz' hQ').trans ?_
    refine (add_le_add (linear_arc z x hx M hz') (ih Q hQ' (by omega))).trans ?_
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

private theorem chord_bound (x y : ℂ) (hx : 1/2 ≤ ‖x‖) (hy : 1/2 ≤ ‖y‖) :
    angle x y ≤ 8 * ‖y - x‖ := by
  let e := fun z : ℂ => Complex.exp (z.arg * Complex.I)
  have he (z : ℂ) : ‖e z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz (z : ℂ) : ‖z‖ • e z = z := by
    rw [Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I _
  have hp : 0 < ‖x‖ := by linarith
  have hq : 0 < ‖y‖ := by linarith
  have ha : angle x y = angle (e x) (e y) := by
    have h : angle (‖x‖ • e x) (‖y‖ • e y) = angle (e x) (e y) := by
      rw [angle_smul_left_of_pos _ _ hp, angle_smul_right_of_pos _ _ hq]
    rwa [hz, hz] at h
  have hnear : ‖y - ‖x‖ • e y‖ ≤ ‖y-x‖ := by
    have h : y - ‖x‖ • e y = (‖y‖ - ‖x‖) • e y := by rw [sub_smul, hz]
    rw [h, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le y x
  have hbound : ‖e x - e y‖ ≤ 4 * ‖y-x‖ := by
    have heq : ‖x‖ * ‖e x - e y‖ = ‖x - ‖x‖ • e y‖ := by
      calc
        _ = ‖‖x‖ • (e x - e y)‖ := by rw [norm_smul, Real.norm_of_nonneg hp.le]
        _ = _ := by rw [smul_sub, hz]
    have ht := dist_triangle x y (‖x‖ • e y)
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev x y, ← heq] at ht
    linarith [mul_le_mul_of_nonneg_right hx (norm_nonneg (e x - e y))]
  rw [ha]
  apply (Complex.angle_le_mul_norm_sub (he x) (he y)).trans
  calc
    _ ≤ 2 * (4 * ‖y-x‖) :=
      mul_le_mul (by linarith [Real.pi_le_four]) hbound (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem arc_error (u v : ℕ → ℂ) (M : ℕ) (hu : ∀ i, i ≤ M → u i ≠ 0)
    (hv : ∀ i, i ≤ M → ‖v i‖ ≤ 1/2) :
    arcSum (fun i => u i * (1 + v i)) M ≤
      arcSum u M + 8 * ∑ i ∈ Finset.range M, ‖v (i+1) - v i‖ := by
  have hl (i) (hi : i ≤ M) : 1/2 ≤ ‖1 + v i‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(v i))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith [hv i hi]
  have hn (i) (hi : i ≤ M) : 1 + v i ≠ 0 :=
    norm_pos_iff.mp (by linarith [hl i hi])
  refine (arc_mul u _ M hu hn).trans (add_le_add_right ?_ _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have ht := Finset.mem_range.mp hi
  simpa only [add_sub_add_left_eq_sub] using chord_bound _ _ (hl i ht.le) (hl _ ht)

end NonnegativeControl
