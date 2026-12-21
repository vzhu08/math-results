import AstraLive.Paint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Real
namespace Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]


namespace CostAux
open scoped Classical

omit [Fintype V] in
theorem same_union {c : ℕ} (e f : Finset V) (h : (e ∩ f).Nonempty)
    (x : V → Fin c) : same (e ∪ f) x ↔ same e x ∧ same f x := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨he, hf⟩ := mem_inter.mp hw
  constructor
  · intro h
    exact ⟨fun u hu v hv => h u (mem_union_left _ hu) v (mem_union_left _ hv),
      fun u hu v hv => h u (mem_union_right _ hu) v (mem_union_right _ hv)⟩
  · rintro ⟨h₁, h₂⟩
    have eq (u) (hu : u ∈ e ∪ f) : x u = x w := by
      rcases mem_union.mp hu with h | h
      · exact h₁ u h w he
      · exact h₂ u h w hf
    exact fun u hu v hv => (eq u hu).trans (eq v hv).symm

omit [Fintype V] in
theorem union_prob (c : ℕ) (hc : 2 ≤ c) (e f : Finset V) (h : (e ∩ f).Nonempty) :
    prob c (e ∪ f) = prob c e * prob c f * (c:ℝ)^((e ∩ f).card - 1) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨he, hf⟩ := mem_inter.mp hw
  have card : (e.card - 1) + (f.card - 1) =
      ((e ∪ f).card - 1) + ((e ∩ f).card - 1) := by
    have := card_union_add_card_inter e f
    have hu := card_pos.mpr (show (e ∪ f).Nonempty from ⟨w, mem_union_left _ he⟩)
    have h₁ := card_pos.mpr (show e.Nonempty from ⟨w, he⟩)
    have h₂ := card_pos.mpr (show f.Nonempty from ⟨w, hf⟩)
    have h₃ := card_pos.mpr (show (e ∩ f).Nonempty from ⟨w, hw⟩)
    omega
  have hn : (c:ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  unfold prob
  rw [div_mul_div_comm, one_mul, ← pow_add, card, pow_add, div_mul_eq_mul_div, one_mul]
  exact (div_eq_div_iff (pow_ne_zero _ hn) (mul_ne_zero (pow_ne_zero _ hn)
    (pow_ne_zero _ hn))).mpr (by ring)

variable (c : ℕ) (hc : 2 ≤ c) (E : I → Finset V)
    (a : I → V) (ha : ∀ i, a i ∈ E i)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem hit_mem (i : I) (x : V → Fin c) : i ∈ hits E x ↔ same (E i) x := by
  simp [hits]

include hc ha in
theorem hit_mass (i : I) :
    avg (fun x : V → Fin c => if i ∈ hits E x then (1:ℝ) else 0) = rate c E i := by
  refine Eq.trans ?_ (same_mass c hc (E i) ⟨a i, ha i⟩)
  apply congrArg avg
  funext x
  by_cases h : same (E i) x <;> simp [hits, h]

include hc ha in
theorem joint (i j : I) (h : (E i ∩ E j).Nonempty) :
    rate c E i * avg (fun x : V → Fin c =>
      if j ∈ hits E (paint E a i x) then (1:ℝ) else 0) =
    rate c E i * rate c E j * (c:ℝ)^((E i ∩ E j).card - 1) := by
  have hu : (E i ∪ E j).Nonempty := ⟨a i, mem_union_left _ (ha i)⟩
  refine Eq.trans ((repaint c hc E a ha) i
    (fun x => if j ∈ hits E x then (1:ℝ) else 0)).symm ?_
  refine Eq.trans ?_ ((same_mass c hc _ hu).trans (union_prob c hc _ _ h))
  apply congrArg avg
  funext x
  by_cases hi : same (E i) x <;> by_cases hj : same (E j) x <;>
    simp [hits, same_union _ _ h, hi, hj]

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem rate_nn (i : I) : 0 ≤ rate c E i :=
  div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)

include hc ha in
theorem joint_bound (i j : I) (hne : i ≠ j) (h : (E i ∩ E j).Nonempty) :
    discrepancy (hits (c := c) E) (paint E a) (rate c E) i j ≤
      rate c E i * rate c E j * (1 + (c:ℝ)^((E i ∩ E j).card - 1)) := by
  let g (x : V → Fin c) := if j ∈ hits E x then (1:ℝ) else 0
  unfold discrepancy
  rw [ite_eq_right hne]
  calc
    _ ≤ rate c E i * (avg g + avg (fun x => g (paint E a i x))) := by
      apply mul_le_mul_of_nonneg_left _ (rate_nn c E i)
      unfold avg
      rw [← add_div, ← sum_add_distrib]
      refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
      intro x _
      by_cases h₁ : j ∈ hits E x <;> by_cases h₂ : j ∈ hits E (paint E a i x) <;>
        norm_num [g, h₁, h₂]
    _ = _ := by
      unfold g
      rw [mul_add, hit_mass c hc E a ha, joint c hc E a ha i j h]
      ring

theorem no_change (i j : I)
    (hn : ¬ ∃ v ∈ (E i).erase (a i), v ∈ E j) :
    discrepancy (hits (c := c) E) (paint E a) (rate c E) i j = 0 := by
  have unchanged (x : V → Fin c) (v : V) (hv : v ∈ E j) : paint E a i x v = x v := by
    by_cases h : v ∈ E i
    · have he : v = a i := by
        by_contra hne
        exact hn ⟨v, mem_erase.mpr ⟨hne, h⟩, hv⟩
      simp [paint, he]
    · simp [paint, h]
  have eq (x : V → Fin c) : j ∈ hits E x ↔ j ∈ hits E (paint E a i x) := by
    rw [hit_mem, hit_mem]
    constructor
    · intro h u hu v hv
      rw [unchanged x u hu, unchanged x v hv]
      exact h u hu v hv
    · intro h u hu v hv
      rw [← unchanged x u hu, ← unchanged x v hv]
      exact h u hu v hv
  simp only [discrepancy, ite_eq_left (eq _), avg, sum_const_zero, zero_div, mul_zero,
    ite_self]

include hc ha in
/-- Charge a single shared non-anchor vertex to its incident intensity.
Larger overlaps are covered directly by the covariance excess. -/
theorem charge (i j : I) :
    discrepancy (hits (c := c) E) (paint E a) (rate c E) i j ≤
      3 * excess c E (rate c E) i j +
      2 * (rate c E i * ∑ v ∈ (E i).erase (a i), if v ∈ E j then rate c E j else 0) := by
  have term (v : V) : 0 ≤ if v ∈ E j then rate c E j else 0 := by
    split
    · exact rate_nn _ _ _
    · exact le_rfl
  have hh : 0 ≤ 2 * (rate c E i *
      ∑ v ∈ (E i).erase (a i), if v ∈ E j then rate c E j else 0) :=
    mul_nonneg (by norm_num) (mul_nonneg (rate_nn _ _ _) (sum_nonneg fun v _ => term v))
  by_cases hij : i = j
  · simpa only [discrepancy, excess, ite_eq_left hij, mul_zero, zero_add] using hh
  have h2 : (2:ℝ) ≤ c := by exact_mod_cast hc
  have h1 : (1:ℝ) ≤ c := le_trans (by norm_num) h2
  have hp := mul_nonneg (rate_nn c E i) (rate_nn c E j)
  rw [excess, ite_eq_right hij]
  by_cases he : ∃ v ∈ (E i).erase (a i), v ∈ E j
  · obtain ⟨v, hv, hj⟩ := he
    have h : (E i ∩ E j).Nonempty := ⟨v, mem_inter.mpr ⟨(mem_erase.mp hv).2, hj⟩⟩
    refine (joint_bound c hc E a ha i j hij h).trans ?_
    by_cases hcard : 2 ≤ (E i ∩ E j).card
    · have hr : (2:ℝ) ≤ (c:ℝ)^((E i ∩ E j).card-1) := by
        refine h2.trans ?_
        simpa only [pow_one] using
          (pow_le_pow_right₀ h1 (show 1 ≤ (E i ∩ E j).card-1 by omega))
      refine le_add_of_le_of_nonneg ?_ hh
      rw [mul_left_comm (3:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    · have hz : (E i ∩ E j).card - 1 = 0 := by omega
      rw [hz, pow_zero, sub_self, mul_zero, mul_zero, zero_add, one_add_one_eq_two, mul_comm _ 2]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (rate_nn c E i))
        (by norm_num)
      simpa only [ite_eq_left hj] using (single_le_sum (fun w _ => term w) hv)
  · rw [no_change c E a i j he]
    exact add_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hp (sub_nonneg.mpr (one_le_pow₀ h1)))) hh

end CostAux

theorem recoloring_cost (c : ℕ) (hc : 2 ≤ c) (E : I → Finset V)
    (a : I → V) (ha : ∀ i, a i ∈ E i) (i : I) :
    let q := rate c E
    (∑ j, discrepancy (hits (c := c) E) (paint E a) q i j) ≤
      3 * (∑ j, excess c E q i j) +
      2 * (q i * ∑ v ∈ (E i).erase (a i), degree E q v) := by
  let q := rate c E
  have hd : (∑ v ∈ (E i).erase (a i), degree E q v) =
      ∑ j, ∑ v ∈ (E i).erase (a i), if v ∈ E j then q j else 0 := by
    simp only [degree, sum_filter]
    rw [sum_comm]
  dsimp only
  rw [hd, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => CostAux.charge c hc E a ha i j

end Colour
