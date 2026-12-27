import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Positivity

open Finset MvPolynomial
noncomputable section
namespace Amrr
namespace Lowest
variable {n : ℕ}

private def wt (d : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, (n-i.val) * d i

private lemma wt_add (d e : Fin n →₀ ℕ) : wt (d+e) = wt d + wt e := by
  simp only [wt,Finsupp.add_apply,Nat.mul_add,Finset.sum_add_distrib]

private lemma wt_single (i : Fin n) : wt (Finsupp.single i 1) = n-i.val := by
  simp [wt,Finsupp.single_apply,mul_ite]

private lemma wt_pos {d : Fin n →₀ ℕ} (hd : d ≠ 0) : 0 < wt d := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (Finsupp.ext h)
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨i,mem_univ i,Nat.mul_pos (Nat.sub_pos_of_lt i.isLt) (Nat.pos_of_ne_zero hi)⟩

/-- A unique term of minimal weight, with coefficient one. -/
private def First (p : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) : Prop :=
  p.coeff d = 1 ∧ ∀ w, p.coeff w ≠ 0 → w = d ∨ wt d < wt w

private lemma at_zero {p : MvPolynomial (Fin n) ℤ} (hp : constantCoeff p = 1) :
    First p 0 := by
  refine ⟨(constantCoeff_eq p).symm.trans hp,?_⟩
  intro w _
  rcases eq_or_ne w 0 with h | h
  · exact .inl h
  · have h0 : wt (0 : Fin n →₀ ℕ) = 0 := by simp [wt]
    exact .inr (h0.symm ▸ wt_pos h)

private lemma geom_first (N : ℕ) (p : MvPolynomial (Fin n) ℤ) (hp : constantCoeff p = 0) :
    First (∑ k ∈ Finset.range (N+1), p^k) 0 := by
  apply at_zero
  rw [map_sum,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ N))]
  · rw [pow_zero,map_one]
  · intro k _ hk
    rw [map_pow,hp,zero_pow hk]

private lemma linear_first (i j : Fin n) (h : i < j) :
    First (X j - X i : MvPolynomial (Fin n) ℤ) (Finsupp.single j 1) := by
  have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ Finsupp.single j 1 :=
    fun he => h.ne (Finsupp.single_left_injective (by decide : (1:ℕ) ≠ 0) he)
  constructor
  · simp only [coeff_sub,coeff_X,ite_eq_right hne,ite_true,sub_zero]
  intro w hw
  by_cases he : Finsupp.single j 1 = w
  · exact .inl he.symm
  by_cases h' : Finsupp.single i 1 = w
  · right
    rw [← h',wt_single,wt_single]
    omega
  exact (hw (by rw [coeff_sub,coeff_X,coeff_X,ite_eq_right he,ite_eq_right h',sub_zero])).elim

private lemma mul_first {p q : MvPolynomial (Fin n) ℤ} {d e : Fin n →₀ ℕ}
    (hp : First p d) (hq : First q e) : First (p*q) (d+e) := by
  have hmin : ∀ a b, p.coeff a * q.coeff b ≠ 0 → wt (a+b) ≤ wt (d+e) → a=d ∧ b=e := by
    intro a b hab hle
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
    rw [wt_add,wt_add] at hle
    rcases hp.2 _ ha with rfl | hu <;> rcases hq.2 _ hb with rfl | hv
    · exact ⟨rfl,rfl⟩
    all_goals omega
  constructor
  · rw [coeff_mul, sum_eq_single_of_mem (d,e) (mem_antidiagonal.mpr rfl)]
    · exact (congrArg₂ (· * ·) hp.1 hq.1).trans (one_mul 1)
    · intro z hz hne
      by_contra hn
      obtain ⟨hd,he⟩ := hmin _ _ hn (le_of_eq (congrArg wt (mem_antidiagonal.mp hz)))
      exact hne (Prod.ext hd he)
  intro w hw
  rcases eq_or_ne w (d+e) with he | he
  · exact .inl he
  right
  by_contra! hle
  apply hw
  rw [coeff_mul]
  apply sum_eq_zero
  intro z hz
  by_contra hn
  have heq := mem_antidiagonal.mp hz
  obtain ⟨hu,hv⟩ := hmin _ _ hn (by rw [heq]; exact hle)
  exact he (heq.symm.trans (congrArg₂ (· + ·) hu hv))

private lemma prod_first {α : Type} (s : Finset α)
    (p : α → MvPolynomial (Fin n) ℤ) (d : α → Fin n →₀ ℕ)
    (h : ∀ i ∈ s, First (p i) (d i)) :
    First (∏ i ∈ s, p i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact at_zero (map_one _)
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    exact mul_first (h a (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

/-- The exponent at j counts the indices strictly below j. -/
private lemma exponent_sum (n : ℕ) :
    (∑ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j), Finsupp.single j (1:ℕ)) =
      Finsupp.equivFunOnFinite.symm (fun i : Fin n => i.val) := by
  ext k
  have h : univ.filter (fun i => i < k) = Iio k := by ext; simp
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq',
    mem_filter,mem_univ,true_and]
  rw [Finset.sum_boole,h,Fin.card_Iio]
  rfl

end Lowest
end Amrr

open Amrr.Lowest in
theorem Amrr.leading (n N : ℕ) :
    let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    let geom := fun z : MvPolynomial (Fin n) ℤ => ∑ k ∈ Finset.range (N + 1), z ^ k
    let ker := (∏ i : Fin n, geom (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) * geom (x i * x j)
    ker.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin n => i.val)) = 1 := by
  intro x geom ker
  have hgeom : First (∏ i : Fin n, geom (x i)) 0 := by
    have h := prod_first univ (fun i => geom (x i)) (fun _ => 0) (fun i _ =>
      geom_first N _ (constantCoeff_X ℤ i))
    simpa only [sum_const_zero] using h
  have hpair : ∀ i j : Fin n, i < j →
      First ((x j - x i) * geom (x i * x j)) (Finsupp.single j 1) := by
    intro i j hij
    have hg := geom_first N (x i * x j) (by rw [map_mul,constantCoeff_X,zero_mul])
    simpa only [add_zero] using mul_first (linear_first i j hij) hg
  have hp : First (∏ i : Fin n, ∏ j ∈ univ.filter (fun j => i < j),
      (x j - x i) * geom (x i * x j))
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j), Finsupp.single j 1) := by
    apply prod_first
    intro i _
    apply prod_first
    exact fun j hj => hpair i j (mem_filter.mp hj).2
  rw [← exponent_sum]
  simpa only [zero_add] using (mul_first hgeom hp).1

end
