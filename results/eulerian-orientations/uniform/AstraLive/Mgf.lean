import AstraLive.Tilt
import AstraLive.Disk

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]

def mass (f : E × Bool ≃ Port V r) (M : Mat) (u : Port V r → Bool) :=
  (∏ v, localProb (fun i => u (v,i))) * ∏ k, M (u (f (k,false))) (u (f (k,true)))

def avg (g : (Slot r → Bool) → ℝ) (u : Port V r → Bool) :=
  (∑ v, g (fun i => u (v,i))) / Fintype.card V

theorem mass_pos (f : E × Bool ≃ Port V r) (M : Mat)
    (hm : ∀ i k, 0 ≤ M i k) (u : Port V r → Bool) : 0 ≤ mass f M u :=
  mul_nonneg (prod_nonneg fun _ _ => local_nonneg _) (prod_nonneg fun _ _ => hm _ _)

theorem massSum (f : E × Bool ≃ Port V r) (M : Mat) (h : ℝ) :
    (∑ u, mass f M u * exp (h * avg bias u)) =
      Z f (fun x => localProb x * exp (h / Fintype.card V * bias x)) M := by
  rw [Z_sum]
  apply sum_congr rfl
  intro u _
  unfold mass avg
  rw [prod_mul_distrib,← exp_sum,← mul_sum]
  have e (t : ℝ) : h * (t / Fintype.card V) = h / Fintype.card V * t := by ring
  rw [e,mul_right_comm]

theorem avg_mul (g : (Slot r → Bool) → ℝ) (u : Port V r → Bool) :
    (Fintype.card V:ℝ)*avg g u = ∑ v, g (fun i => u (v,i)) := by
  unfold avg
  cases isEmpty_or_nonempty V
  · simp
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem averages (hr : 2 ≤ r) (u : Port V r → Bool) :
    |avg bias u| ≤ 1 ∧ 0 ≤ avg mixed u ∧ avg mixed u ≤ 1 := by
  have m : 0 ≤ avg mixed u := div_nonneg (sum_nonneg (fun v _ => (ranges hr _).2.1))
    (Nat.cast_nonneg _)
  cases isEmpty_or_nonempty V
  · simp [avg]
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_,m,?_⟩
  · rw [avg,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun v _ => (ranges hr _).1)).trans
    simp
  · rw [avg,div_le_iff₀ hn]
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun v _ => (ranges hr _).2.2)).trans
    simp

private theorem small (j m : ℝ) (hj : 0 ≤ j) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    exp (j*m) ≤ exp (j^2) * (1+j*m) := by
  let t := j * m
  have ht : 0 ≤ t := mul_nonneg hj hm
  have htj : t ≤ j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm' hj
  have hp : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have hinv : (1 + t)⁻¹ ≤ 1 + j ^ 2 - t := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith only [mul_le_mul htj htj ht hj, mul_nonneg (sq_nonneg j) ht]
  change exp t ≤ exp (j ^ 2) * (1 + t)
  calc
    exp t ≤ exp (j ^ 2 + log (1 + t)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hinv, hlog]
    _ = exp (j ^ 2) * (1 + t) := by
      rw [Real.exp_add, Real.exp_log hp]

theorem sum_le_Z (hr : 2 ≤ r) (f : E × Bool ≃ Port V r) (M : Mat)
    (hm : ∀ i k, 0 ≤ M i k) (j h : ℝ) (hj : 0 ≤ j) :
    (∑ u, mass f M u *
      exp (Fintype.card V * (j*avg mixed u + h*avg bias u))) ≤
    exp (Fintype.card V * j^2) * Z f (fun x => alter j x * exp (h * bias x)) M := by
  rw [Z_sum,mul_sum]
  apply sum_le_sum
  intro u _
  let x (v : V) := fun i => u (v,i)
  have he : exp (Fintype.card V * (j*avg mixed u + h*avg bias u)) =
      ∏ v, (exp (j*mixed (x v))*exp (h*bias (x v))) := by
    rw [prod_mul_distrib,← exp_sum,← exp_sum,← exp_add,← mul_sum,← mul_sum]
    rw [mul_add,mul_left_comm _ j,mul_left_comm (Fintype.card V:ℝ) h,avg_mul,avg_mul]
  rw [mass,he,mul_right_comm,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun _ _ => hm _ _))
  rw [show exp (Fintype.card V * j^2) = ∏ _v : V, exp (j^2) by
    rw [exp_nat_mul,prod_const,card_univ],← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀ (fun v _ => mul_nonneg (local_nonneg _) (by positivity))
  intro v _
  have h' := small j (mixed (x v)) hj (ranges hr _).2.1 (ranges hr _).2.2
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (exp_pos _).le)
    (local_nonneg (x v)))
  apply le_of_eq
  unfold alter x
  ring

end PortField
end
