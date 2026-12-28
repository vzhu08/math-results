import AstraLive.Fold
import AstraLive.Moments
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh


namespace ConvAux

lemma sign_sq (n : ℕ) : sign n * sign n = 1 := by
  unfold sign
  rw [← mul_pow]
  norm_num

lemma parity (k : ℕ) : (-1 : ℝ)^((k+1)^2 - 1) = sign (k+1) := by
  induction k with
  | zero => norm_num [sign]
  | succ k ih =>
    have e : (k+1+1)^2 - 1 = ((k+1)^2 - 1) + (2*(k+1) + 1) := by
      have h : 0 < (k+1)^2 := by positivity
      rw [show (k+1+1)^2 = (k+1)^2 + (2*(k+1)+1) by ring]
      omega
    rw [e, pow_add, ih, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    unfold sign
    rw [← pow_succ]

lemma left_power (k : ℕ) (s : ℝ) :
    X s * X s ^ ((k+1)^2 - 1) = φ (k+1) s := by
  have h : 1 ≤ (k+1)^2 := by
    have h' : 0 < (k+1)^2 := by positivity
    omega
  rw [← pow_succ', Nat.sub_add_cancel h]
  unfold X φ rate
  rw [← Real.exp_nat_mul, Nat.cast_pow]
  congr 1
  ring

lemma right_power (k : ℕ) (s : ℝ) :
    X s * (-X s) ^ ((k+1)^2 - 1) = sign (k+1) * φ (k+1) s := by
  rw [show -X s = (-1 : ℝ) * X s by ring, mul_pow, parity, mul_left_comm, left_power]

lemma left_eval {N : ℕ} (r : Fin N → ℝ) (s : ℝ) :
    X s * ev N r (X s) = ∑ j : Fin N, r j * φ (j.val+1) s := by
  rw [ev, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, left_power]

lemma right_eval {N : ℕ} (r : Fin N → ℝ) (s : ℝ) :
    X s * ev N r (-X s) = ∑ j : Fin N, r j * sign (j.val+1) * φ (j.val+1) s := by
  rw [ev, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, right_power, mul_assoc]

lemma int_eval {T : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hs : μ (Icc 0 T)ᶜ = 0)
    {N : ℕ} (r : Fin N → ℝ) :
    (∫ s, ∑ j : Fin N, r j * φ (j.val+1) s ∂μ) =
      ∑ j : Fin N, r j * (∫ s, φ (j.val+1) s ∂μ) := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun j _ => (Sep.int_of_support hs (Sep.phi_cont _)).const_mul _

lemma swapped {c T : ℝ} {b : ℕ → ℝ} {μ : Bool → Measure ℝ}
    (hf : Feasible c b T μ) (i : Bool) (n : ℕ) (hn : 0 < n) :
    (∫ s, φ n s ∂μ i) + sign n * (∫ s, φ n s ∂μ (!i)) =
      (if i then sign n else 1) * rhs c b T n := by
  unfold rhs
  rw [← hf.2 n hn]
  cases i
  · simp
  simp only [Bool.not_true, ite_true, mul_add, ← mul_assoc, sign_sq, one_mul, add_comm]

lemma total {c T : ℝ} {b : ℕ → ℝ} {μ : Bool → Measure ℝ}
    (hf : Feasible c b T μ) (i : Bool) {N : ℕ} (r : Fin N → ℝ) :
    (∫ s, X s * ev N r (X s) ∂μ i) + (∫ s, X s * ev N r (-X s) ∂μ (!i)) =
    ∑ j : Fin N, r j * ((if i then sign (j.val+1) else 1) * rhs c b T (j.val+1)) := by
  have h (j : Bool) : IsFiniteMeasure (μ j) := (hf.1 j).1
  simp_rw [left_eval r, right_eval r]
  rw [int_eval (hf.1 i).2 r, int_eval (hf.1 (!i)).2 (fun j => r j * sign (j.val+1)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ← mul_add, swapped hf i _ (Nat.succ_pos _)]

lemma poly_range {p : ℕ → ℝ} {N : ℕ} (hp : ∀ n > N, p n = 0) (h0 : p 0 = 0)
    (i : Bool) (s : ℝ) :
    poly p i s = ∑ j : Fin N,
      (if i then sign (j.val+1) else 1) * p (j.val+1) * φ (j.val+1) s := by
  rw [poly, tsum_eq_sum (s := Finset.range (N+1)), Finset.sum_range_succ', h0,
    mul_zero, zero_mul, add_zero, Fin.sum_univ_eq_sum_range
      (fun j => (if i then sign (j+1) else 1) * p (j+1) * φ (j+1) s)]
  intro n hn
  rw [Finset.mem_range] at hn
  rw [hp n (by omega), mul_zero, zero_mul]

end ConvAux

open ConvAux

theorem matching {c T : ℝ} {b : ℕ → ℝ} {μ ν : Bool → Measure ℝ}
    (hf : Feasible c b T μ) (hg : Feasible c b T ν) (i : Bool) {N : ℕ} (r : Fin N → ℝ) :
    (∫ s, X s * ev N r (X s) ∂μ i) + (∫ s, X s * ev N r (-X s) ∂μ (!i)) =
      (∫ s, X s * ev N r (X s) ∂ν i) + (∫ s, X s * ev N r (-X s) ∂ν (!i)) := by
  exact (total hf i r).trans (total hg i r).symm

theorem convert_poly {p : ℕ → ℝ} (hp : (Function.support p).Finite) (h0 : p 0 = 0) (i : Bool) :
    ∃ N : ℕ, 0 < N ∧ ∃ r : Fin N → ℝ, (∀ s, X s * ev N r (X s) = poly p i s) ∧
      (∀ s, X s * ev N r (-X s) = poly p (!i) s) := by
  obtain ⟨M, hM⟩ := hp.bddAbove
  let N := M + 1
  have hp' (n : ℕ) (hn : N < n) : p n = 0 := by
    by_contra h
    have := hM (show n ∈ Function.support p from h)
    exact (not_le.mpr ((Nat.lt_succ_self M).trans hn)) this
  let r : Fin N → ℝ := fun j => (if i then sign (j.val+1) else 1) * p (j.val+1)
  refine ⟨N, Nat.succ_pos _, r, ?_, ?_⟩
  · intro s
    rw [left_eval, poly_range hp' h0]
  intro s
  rw [right_eval, poly_range hp' h0]
  apply Finset.sum_congr rfl
  intro j _
  cases i
  · simp [r, mul_comm]
  simp only [r, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, one_mul]
  rw [mul_right_comm (sign _) (p _) (sign _), sign_sq, one_mul]

end HeatBoundary.Mesh
