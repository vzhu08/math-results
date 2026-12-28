import AstraLive.Divisor

noncomputable section
namespace Kohn

theorem skew_of_divisors {ι : Type} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (A B C : ι → ℂ) (R S : ι → ℕ)
    (he : ∀ i, A i ^ k = 1 ∧ B i ^ k = 1 ∧ orderOf (A i) = orderOf (B i)) :
    let f := fun a b : ℕ =>
      ∑ i, C i * (a : ℂ) ^ R i * (b : ℂ) ^ S i * A i ^ a * B i ^ b
    (∀ n : ℕ, 0 < n → (∑ a ∈ n.divisors, f a (n / a)) = 0) →
      ∀ a b : ℕ, f a b = -f b a := by
  intro f hd
  let A' := Sum.elim A B
  let B' := Sum.elim B A
  let C' := Sum.elim C C
  let R' := Sum.elim R S
  let S' := Sum.elim S R
  let g := fun a b : ℕ => ∑ i, C' i * (a:ℂ)^R' i * (b:ℂ)^S' i * A' i^a * B' i^b
  have h (a b : ℕ) : g a b = f a b + f b a := by
    unfold g f
    rw [Fintype.sum_sum_type]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      simp only [C',A',B',R',S',Sum.elim_inr]
      ring
  have he' (i) : A' i ^ k = 1 ∧ B' i ^ k = 1 ∧ orderOf (A' i) = orderOf (B' i) := by
    rcases i with i|i
    · exact he i
    · exact ⟨(he i).2.1,(he i).1,(he i).2.2.symm⟩
  have hs (a b) : g a b = g b a := by rw [h,h,add_comm]
  have ht (n : ℕ) (hn : 0 < n) : (∑ a ∈ n.divisors, g a (n/a)) = 0 := by
    simp only [h, Finset.sum_add_distrib]
    rw [← swap_sum f,hd n hn,zero_add]
  intro a b
  exact eq_neg_of_add_eq_zero_left ((h a b).symm.trans (invert k hk A' B' C' R' S' he' hs ht a b))

theorem divisor_of_skew {f : ℕ → ℕ → ℂ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → f a b = -f b a) (n : ℕ) (hn : 0 < n) :
    (∑ a ∈ n.divisors, f a (n / a)) = 0 := by
  apply add_self_eq_zero.mp
  conv_lhs => rhs; rw [swap_sum f]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a ha' => ?_
  have hp := Nat.pos_of_mem_divisors ha'
  have hq := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors ha')) hp
  rw [ha a (n/a) hp hq,neg_add_cancel]

end Kohn
