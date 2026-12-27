import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

open MvPolynomial Finset
noncomputable section
namespace Amrr.Truncation

variable {n : ℕ}

private def degree (d : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, d i

private lemma degree_add (d e : Fin n →₀ ℕ) : degree (d+e) = degree d + degree e := by
  simp only [degree,Finsupp.add_apply,Finset.sum_add_distrib]

/-- Every nonzero coefficient has total degree at least k. -/
private def Above (p : MvPolynomial (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ d, p.coeff d ≠ 0 → k ≤ degree d

variable {p q : MvPolynomial (Fin n) ℤ} {k l : ℕ}

private lemma base (p : MvPolynomial (Fin n) ℤ) : Above p 0 :=
  fun _ _ => Nat.zero_le _

private lemma variable_pos (i : Fin n) : Above (X i : MvPolynomial (Fin n) ℤ) 1 := by
  intro d hd
  rw [coeff_X] at hd
  by_cases h : Finsupp.single i 1 = d
  · rw [← h]
    simp [degree,Finsupp.single_apply]
  · exact (hd (ite_eq_right h)).elim

private lemma diff (hp : Above p k) (hq : Above q k) : Above (p-q) k := by
  intro d hd
  rw [coeff_sub] at hd
  rcases eq_or_ne (p.coeff d) 0 with h | h
  · exact hq _ (fun e => hd (by rw [e,h,sub_zero]))
  exact hp _ h

private lemma plus (hp : Above p k) (hq : Above q k) : Above (p+q) k := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hd
  rcases eq_or_ne (p.coeff d) 0 with h | h
  · exact hq _ (fun e => hd (by rw [e,h,add_zero]))
  exact hp _ h

private lemma times (hp : Above p k) (hq : Above q l) : Above (p*q) (k+l) := by
  intro d hd
  rw [coeff_mul] at hd
  obtain ⟨z,hz,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
  rw [← mem_antidiagonal.mp hz,degree_add]
  exact Nat.add_le_add (hp _ h₁) (hq _ h₂)

private lemma power (hp : Above p 1) (m : ℕ) : Above (p^m) m := by
  induction m with
  | zero => exact base _
  | succ m ih => rw [pow_succ]; exact times ih hp

private lemma prod_bound {α : Type} (s : Finset α)
    (f : α → MvPolynomial (Fin n) ℤ) (w : α → ℕ) (h : ∀ i, Above (f i) (w i)) :
    Above (∏ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact base _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact times (h a) ih

private lemma error_mul (hp : Above (1-p) k) (hq : Above (1-q) k) :
    Above (1-p*q) k := by
  rw [show 1-p*q = (1-p)+p*(1-q) by ring]
  exact plus hp (by simpa only [zero_add] using times (base p) hq)

private lemma error_prod {α : Type} (s : Finset α)
    (f : α → MvPolynomial (Fin n) ℤ) (h : ∀ i, Above (1-f i) k) :
    Above (1-∏ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sub_self]
    intro d hd
    exact (hd rfl).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact error_mul (h a) ih

private lemma error_power (hp : Above p 1) (m : ℕ) : Above (1-(1-p^m)) m := by
  rw [sub_sub_cancel]
  exact power hp m

private lemma index_sum (n : ℕ) : (∑ i : Fin n, i.val) = n*(n-1)/2 :=
  (Fin.sum_univ_eq_sum_range (fun i => i) n).trans (sum_range_id n)

private lemma pair_count (n : ℕ) :
    (∑ i : Fin n, ∑ _j ∈ univ.filter (fun j => i < j), (1:ℕ)) = n*(n-1)/2 := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm,← index_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : univ.filter (fun i => i < j) = Iio j := by ext; simp
  rw [Finset.sum_boole,h,Fin.card_Iio,Nat.cast_id]

end Amrr.Truncation

open Amrr.Truncation in
theorem Amrr.truncate_error (n : ℕ) :
    let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    let N := n * (n - 1) / 2
    let target := (∏ i : Fin n, (1 + x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) * (1 + x j + x i * x j)
    let err := (∏ i : Fin n, (1 - x i ^ (N + 1))) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (1 - (x i * x j) ^ (N + 1))
    let e := Finsupp.equivFunOnFinite.symm (fun i : Fin n => 2 * i.val)
    (target * err).coeff e = target.coeff e := by
  intro x N target err e
  have he : degree e = 2*N := by
    change (∑ i : Fin n, 2*i.val) = 2*(n*(n-1)/2)
    rw [← Finset.mul_sum,index_sum]
  have ht : Above target N := by
    unfold target
    have hp : Above (∏ i : Fin n, ∏ j ∈ univ.filter (fun j => i < j),
        (x j - x i) * (1 + x j + x i * x j)) N := by
      unfold N
      rw [← pair_count]
      apply prod_bound
      intro i
      apply prod_bound
      intro j
      exact times (diff (variable_pos j) (variable_pos i)) (base _)
    simpa only [zero_add] using times (base (∏ i : Fin n, (1 + x i))) hp
  have herr : Above (1-err) (N+1) := by
    unfold err
    apply error_mul
    · apply error_prod
      intro i
      exact error_power (variable_pos i) _
    · apply error_prod
      intro i
      apply error_prod
      intro j
      exact error_power (times (variable_pos i) (base (x j))) _
  have hz : (target * (1-err)).coeff e = 0 := by
    by_contra h
    have hle := times ht herr e h
    omega
  rw [mul_sub,mul_one,coeff_sub] at hz
  exact (sub_eq_zero.mp hz).symm

end
