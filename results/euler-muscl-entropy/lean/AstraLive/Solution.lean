import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem EulerMinmod.five_cells :
    let add (a : ℚ) (x y : ℚ × ℚ × ℚ) :=
      (x.1 + a*y.1, x.2.1 + a*y.2.1, x.2.2 + a*y.2.2)
    let prim (x : ℚ × ℚ × ℚ) :=
      (x.1, x.2.1/x.1, (x.2.2 - x.2.1^2/(2*x.1))/x.1^2)
    let cons (z : ℚ × ℚ × ℚ) :=
      (z.1, z.1*z.2.1, z.1^2*z.2.2 + z.1*z.2.1^2/2)
    let flux (z : ℚ × ℚ × ℚ) :=
      (z.1*z.2.1, z.1*z.2.1^2 + z.1^2*z.2.2,
       z.2.1*(2*z.1^2*z.2.2 + z.1*z.2.1^2/2))
    let mm (a b : ℚ) := max 0 (min a b) + min 0 (max a b)
    let side (U : Fin 5 → ℚ × ℚ × ℚ) (i : Fin 5) (d : ℚ) :=
      let z := prim (U i)
      let x := add (-1) z (prim (U (i-1)))
      let y := add (-1) (prim (U (i+1))) z
      add (d/2) z (mm x.1 y.1, mm x.2.1 y.2.1, mm x.2.2 y.2.2)
    let speed : ℚ := 2001/1000
    let step (U : Fin 5 → ℚ × ℚ × ℚ) (i : Fin 5) :=
      let f := fun j => flux (side U j 1)
      add (1/(10*speed)) (U i) (add (-1) (f (i-1)) (f i))
    let X := fun i : Fin 5 =>
      let r : ℚ := match i.val with | 0 => 0 | 1 => 16 | 2 => 26 | 3 => 43 | _ => 48
      let v : ℚ := match i.val with | 0 => 80 | 1 => 64 | 2 => 58 | 3 => 43 | _ => 32
      cons (1+r/80000, 1+v/80000, 1/2)
    let Y := step X
    let Z := step Y
    let W := fun i => prim (add (1/2) (X i) (add (-1) (Z i) (X i)))
    let pos (z : ℚ × ℚ × ℚ) := 0 < z.1 ∧ 0 < z.2.2
    let right (z : ℚ × ℚ × ℚ) :=
      pos z ∧ 0 < z.2.1 ∧ 2*z.1*z.2.2 < z.2.1^2
    let good (U : Fin 5 → ℚ × ℚ × ℚ) (i : Fin 5) :=
      let z := prim (U i)
      pos z ∧ 0 < z.2.1 ∧ z.2.1 < speed ∧ 2*z.1*z.2.2 ≤ (speed-z.2.1)^2 ∧
      right (side U i (-1)) ∧ right (side U i 1)
    let guard :=
      (prim (X 0)).2.1 + 1 = speed ∧ (prim (X 0)).1 = 1 ∧
      (∀ i, (prim (X i)).2.2 = 1/2 ∧ good X i ∧ good Y i ∧ pos (prim (Z i)) ∧ pos (W i)) ∧
      (∑ i, (prim (X i)).1) = ∑ i, (W i).1 ∧
      (8 / 10^12 : ℚ) < ∑ i, (W i).1 * (1 - 2 * (W i).2.2)
    let entropy (z : ℚ × ℚ × ℚ) := -(z.1 : ℝ) * Real.log (z.2.2 : ℝ)
    guard ∧ (∑ i, entropy (prim (X i))) + 8 / 10^12 < ∑ i, entropy (W i) := by
  have lower (A B : Fin 5 → ℚ × ℚ × ℚ)
      (ha : ∀ i, (A i).2.2 = 1/2)
      (hp : ∀ i, 0 < (B i).1 ∧ 0 < (B i).2.2)
      (hm : (∑ i, (A i).1) = ∑ i, (B i).1)
      (hg : (8 / 10^12 : ℚ) < ∑ i, (B i).1 * (1 - 2 * (B i).2.2)) :
      (∑ i, -((A i).1 : ℝ) * Real.log ((A i).2.2 : ℝ)) + 8/10^12 <
        ∑ i, -((B i).1 : ℝ) * Real.log ((B i).2.2 : ℝ) := by
    have hmass : (∑ i, ((A i).1 : ℝ)) = ∑ i, ((B i).1 : ℝ) := by
      exact_mod_cast hm
    have hgain : (8 / 10^12 : ℝ) <
        ∑ i, ((B i).1 : ℝ) * (1 - 2 * ((B i).2.2 : ℝ)) := by
      have hc : ((8 / 10^12 : ℚ) : ℝ) <
          ((∑ i, (B i).1 * (1 - 2 * (B i).2.2) : ℚ) : ℝ) := Rat.cast_lt.mpr hg
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_sum,
        Rat.cast_mul, Rat.cast_sub, Rat.cast_one] using hc
    have hinit : (∑ i, -((A i).1 : ℝ) * Real.log ((A i).2.2 : ℝ)) =
        ∑ i, ((B i).1 : ℝ) * Real.log 2 := by
      simp only [ha, Rat.cast_inv, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        one_div, Real.log_inv, neg_mul_neg]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hmass]
    rw [hinit]
    refine lt_of_lt_of_le (add_lt_add_right hgain _) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    have hr : (0:ℝ) < (B i).1 := by exact_mod_cast (hp i).1
    have hs : (0:ℝ) < (B i).2.2 := by exact_mod_cast (hp i).2
    have hlog := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) hs)
    rw [Real.log_mul (by norm_num) hs.ne'] at hlog
    linarith only [mul_le_mul_of_nonneg_left hlog hr.le]
  intro add prim cons flux mm side speed step X Y Z W pos right good cert entropy
  have hc : cert := by decide +revert +kernel
  refine ⟨hc, lower (fun i => prim (X i)) W ?_ ?_ hc.2.2.2.1 hc.2.2.2.2⟩
  · exact fun i => (hc.2.2.1 i).1
  · exact fun i => (hc.2.2.1 i).2.2.2.2
