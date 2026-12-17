import AstraLive.Rot

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

open scoped ComplexConjugate
open Polynomial

theorem local_nonneg (u : Slot r → Bool) : 0 ≤ localProb u := by
  unfold localProb
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem dual_pos (hr : 2 ≤ r) (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ 1) :
    (∀ u : Slot r → Bool, 0 ≤ dual j u) ∧ 0 < dual (r := r) j (fun _ => false) ∧
    ∀ u : Slot r → Bool, dual j (fun i => !(u i)) = dual j u := by
  have f (u : Slot r → Bool) : 0 < 1 + j * (1/2 - mixed u) := by
    nlinarith [mul_nonneg hj (sub_nonneg.mpr (ranges hr u).2.2)]
  refine ⟨fun u => mul_nonneg (local_nonneg u) (f u).le,?_,?_⟩
  · rw [dual,local_zero,one_mul]
    exact f _
  intro u
  rw [dual,dual,local_flip,mixed,mixed,(alter_flip j u).2,neg_sq]

private theorem linear_free (t : ℝ) (w : ℂ) (hw : ‖w‖ < 1) :
    1+w+Complex.I*(t:ℂ)*(1-w) ≠ 0 := by
  let a : ℂ := 1 + Complex.I * (t : ℂ)
  have ha : a ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [a] at hr
  have hc : conj a = 1 - Complex.I * (t : ℂ) := by
    simp [a, sub_eq_add_neg]
  intro h
  have hz : a + conj a * w = 0 := by
    rw [hc, sub_mul, one_mul, ← add_sub_assoc]
    rw [mul_sub, mul_one, ← add_sub_assoc, add_right_comm (1 : ℂ) w] at h
    exact h
  have he : conj a * w = -a := by
    calc
      conj a * w = -a + (a + conj a * w) := by
        rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -a := by rw [hz, add_zero]
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_mul, Complex.norm_conj, norm_neg] at hn
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hw).ne hn

theorem circle (hr : 2 ≤ r) (j : ℝ) (hj : 0 ≤ j) (z : ℂ) (hz : ‖z‖ < 1) :
    (∑ u : Slot r → Bool, (dual j u:ℂ) * ∏ i, if u i then z else 1) ≠ 0 := by
  let p : ℝ[X] := (1+X^2)^(r-2)*((1+X^2)^2+C (j/2)*(1-X^2)^2)
  have d (t : ℝ) : site (dual (r := r) j) (fun _ => weight t) = p.eval t := by
    rw [dual_site hr]
    simp [p,weight]
  have h : (∑ u : Slot r → Bool, (dual j u:ℂ) * ∏ i, if u i then z else 1) =
      (p.map Complex.ofRealHom).eval z := by
    refine Eq.trans ?_ (extend _ p d z)
    congr 1
    exact congrArg (@Finset.univ (Slot r → Bool)) (Subsingleton.elim _ _)
  rw [h]
  simp only [p,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,
    Polynomial.map_sub,map_C,eval_mul,eval_add,eval_pow,eval_one,eval_X,eval_sub,eval_C,
    map_X]
  have hw : ‖z^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  apply mul_ne_zero (pow_ne_zero _ (by simpa using linear_free 0 (z^2) hw))
  let t := √(j/2)
  have ts : (t:ℂ)^2 = ((j/2:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow,show t^2 = j/2 from sq_sqrt (by positivity)]
  change (1+z^2)^2 + ((j/2:ℝ):ℂ) * (1-z^2)^2 ≠ 0
  rw [← ts]
  convert mul_ne_zero (linear_free t (z^2) hw) (linear_free (-t) (z^2) hw) using 1
  rw [Complex.ofReal_neg]
  have hI : Complex.I^2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI]
  ring

end PortField
end
