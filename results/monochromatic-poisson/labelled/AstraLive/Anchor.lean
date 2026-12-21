import AstraLive.ColourModel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Real
namespace Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

namespace AnchorAux

omit [Fintype V] in
/-- Each non-anchor vertex is charged in both orders. -/
theorem charge_edge (s : Finset V) (a : V) (ha : a ∈ s)
    (d : V → ℝ) (hd : ∀ v, 0 ≤ d v) (hm : ∀ v ∈ s, d v ≤ d a) :
    2 * (∑ v ∈ s.erase a, d v) ≤ ∑ p ∈ s.offDiag, min (d p.1) (d p.2) := by
  let t := s.erase a
  have hdis : Disjoint ({a} ×ˢ t) (t ×ˢ {a}) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have hp' := mem_singleton.mp (mem_product.mp hp).1
    exact (mem_erase.mp (mem_product.mp hq).1).1 hp'
  have hsub : ({a} ×ˢ t ∪ t ×ˢ {a}) ⊆ s.offDiag := by
    intro p hp
    apply mem_offDiag.mpr
    rcases mem_union.mp hp with h | h
    · have h1 := mem_singleton.mp (mem_product.mp h).1
      have h2 := mem_erase.mp (mem_product.mp h).2
      rw [h1]
      exact ⟨ha, h2.2, Ne.symm h2.1⟩
    · have h1 := mem_erase.mp (mem_product.mp h).1
      have h2 := mem_singleton.mp (mem_product.mp h).2
      rw [h2]
      exact ⟨h1.2, ha, h1.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun p : V × V => min (d p.1) (d p.2)) hsub
    (fun p _ _ => le_min (hd _) (hd _)))
  rw [two_mul, sum_union hdis, sum_product, sum_product, sum_singleton]
  apply le_of_eq
  congr 1
  · exact sum_congr rfl fun v hv => (min_eq_right (hm v (mem_erase.mp hv).2)).symm
  · refine sum_congr rfl ?_
    intro v hv
    rw [sum_singleton]
    exact (min_eq_left (hm v (mem_erase.mp hv).2)).symm

noncomputable def part (E : I → Finset V) (q : I → ℝ) (i : I) (p : V × V) :=
  if p ∈ (E i).offDiag then q i else 0

omit [DecidableEq I] in
theorem charge (E : I → Finset V) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (a : I → V) (ha : ∀ i, a i ∈ E i)
    (d : V → ℝ) (hd : ∀ v, 0 ≤ d v) (hm : ∀ i, ∀ v ∈ E i, d v ≤ d (a i)) :
    2 * (∑ i, q i * ∑ v ∈ (E i).erase (a i), d v) ≤
      ∑ p : V × V, (∑ i, part E q i p) * min (d p.1) (d p.2) := by
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (charge_edge (E i) (a i) (ha i) d hd (hm i)) (hq i)).trans
  rw [mul_sum]
  have he := sum_subset (f := fun p => part E q i p * min (d p.1) (d p.2))
    (subset_univ (E i).offDiag) (by intro p _ hp; simp [part, hp])
  rw [← he]
  exact le_of_eq (sum_congr rfl fun p hp => by simp [part, hp])

omit [Fintype V] [DecidableEq V] in
theorem off_card (s : Finset V) : s.offDiag.card = 2 * s.card.choose 2 := by
  rw [offDiag_card]
  simpa [Nat.descFactorial, Nat.factorial, Nat.sub_mul] using
    (Nat.descFactorial_eq_factorial_mul_choose s.card 2)

omit [Fintype I] [DecidableEq I] in
/-- Expand the ordered-pair weight square, retaining just the common endpoints. -/
theorem part_prod (E : I → Finset V) (q : I → ℝ) (i j : I) :
    (∑ p : V × V, part E q i p * part E q j p) =
      (((E i ∩ E j).offDiag.card : ℝ) * (q i * q j)) := by
  have he := sum_subset (f := fun p => part E q i p * part E q j p)
    (subset_univ (E i ∩ E j).offDiag) (by
      intro p _ hp
      rw [offDiag_inter, mem_inter] at hp
      by_cases h : p ∈ (E i).offDiag
      · have hn : p ∉ (E j).offDiag := fun h' => hp ⟨h, h'⟩
        simp [part, hn]
      · simp [part, h])
  rw [← he]
  calc
    _ = ∑ _p ∈ (E i ∩ E j).offDiag, q i * q j := by
      apply sum_congr rfl
      intro p hp
      rw [offDiag_inter, mem_inter] at hp
      simp [part, hp.1, hp.2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

omit [Fintype V] [Fintype I] in
theorem pair_bound (E : I → Finset V) (c R : ℕ) (hc : 2 ≤ c)
    (hr : ∀ i, (E i).card ≤ R) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (i j : I) :
    ((E i ∩ E j).offDiag.card : ℝ) * (q i * q j) ≤
      2 * (Nat.choose R 2 : ℝ) *
        ((if i = j then (q i)^2 else 0) + excess c E q i j / (c-1:ℝ)) := by
  have hcard : (E i ∩ E j).card ≤ R :=
    (card_le_card inter_subset_left).trans (hr i)
  have hnum : ((E i ∩ E j).offDiag.card : ℝ) ≤ 2 * (Nat.choose R 2 : ℝ) := by
    rw [off_card]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 hcard)
  by_cases hij : i = j
  · subst j
    apply (mul_le_mul_of_nonneg_right hnum (mul_nonneg (hq i) (hq i))).trans
    simp [excess, sq]
  rw [excess, ite_eq_right hij, ite_eq_right hij, zero_add]
  by_cases h : 2 ≤ (E i ∩ E j).card
  · have hc' : (2:ℝ) ≤ c := by exact_mod_cast hc
    have hp : (c:ℝ) ≤ (c:ℝ)^((E i ∩ E j).card-1) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ c by linarith)
        (show 1 ≤ (E i ∩ E j).card - 1 by omega)
    refine mul_le_mul hnum ?_ (mul_nonneg (hq i) (hq j)) (by positivity)
    apply (le_div_iff₀ (show (0:ℝ) < c-1 by linarith)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hp]) (mul_nonneg (hq i) (hq j))
  · have h0 : (E i ∩ E j).card - 1 = 0 := by omega
    rw [off_card, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp [h0]

theorem square_bound (E : I → Finset V) (c R : ℕ) (hc : 2 ≤ c)
    (hr : ∀ i, (E i).card ≤ R) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∑ p : V × V, (∑ i, part E q i p)^2) ≤
      2 * ((Nat.choose R 2 : ℝ) * ((∑ i, (q i)^2) +
        (∑ i, ∑ j, excess c E q i j) / (c-1:ℝ))) := by
  calc
    _ = ∑ i, ∑ j, ((E i ∩ E j).offDiag.card : ℝ) * (q i * q j) := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => part_prod E q i j
    _ ≤ ∑ i, ∑ j, 2 * (Nat.choose R 2 : ℝ) *
        ((if i = j then (q i)^2 else 0) + excess c E q i j / (c-1:ℝ)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pair_bound E c R hc hr q hq i j
    _ = _ := by simp [← mul_sum, sum_add_distrib, div_eq_mul_inv, ← sum_mul, mul_assoc]

omit [DecidableEq V] in
theorem weighted (d : V → ℝ) (hd : ∀ v, 0 ≤ d v) (w : V × V → ℝ)
    (H : ℝ) (hw : (∑ p, (w p)^2) ≤ 2 * H) :
    (∑ p, w p * min (d p.1) (d p.2)) ≤ √2 * (∑ v, d v) * √H := by
  have hH : 0 ≤ 2 * H := (sum_nonneg fun p _ => sq_nonneg (w p)).trans hw
  have hD : 0 ≤ ∑ v, d v := sum_nonneg fun v _ => hd v
  have hm : (∑ p : V × V, (min (d p.1) (d p.2))^2) ≤ (∑ v, d v)^2 := by
    calc
      _ ≤ ∑ p : V × V, d p.1 * d p.2 := by
        apply sum_le_sum
        intro p _
        rw [sq]
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
          (le_min (hd _) (hd _)) (hd _)
      _ = _ := by rw [Fintype.sum_prod_type, sq, sum_mul_sum]
  have hcs := (sum_mul_sq_le_sq_mul_sq univ w (fun p => min (d p.1) (d p.2))).trans
    (mul_le_mul hw hm (sum_nonneg fun _ _ => sq_nonneg _) hH)
  apply (Real.le_sqrt_of_sq_le hcs).trans
  rw [Real.sqrt_mul hH, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hD]
  exact le_of_eq (by ring)

end AnchorAux

theorem anchor (E : I → Finset V) (c R : ℕ) (hc : 2 ≤ c)
    (hr : ∀ i, (E i).card ≤ R) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (a : I → V) (ha : ∀ i, a i ∈ E i)
    (hm : ∀ i, ∀ v ∈ E i, degree E q v ≤ degree E q (a i)) :
    2 * (∑ i, q i * ∑ v ∈ (E i).erase (a i), degree E q v) ≤
      √2 * (∑ v, degree E q v) *
        √((Nat.choose R 2 : ℝ) * ((∑ i, (q i)^2) + (∑ i, ∑ j, excess c E q i j) / (c-1:ℝ))) := by
  have hd : ∀ v, 0 ≤ degree E q v := fun _ => sum_nonneg fun i _ => hq i
  apply (AnchorAux.charge E q hq a ha (degree E q) hd hm).trans
  exact AnchorAux.weighted (degree E q) hd _ _ (AnchorAux.square_bound E c R hc hr q hq)

end Colour
