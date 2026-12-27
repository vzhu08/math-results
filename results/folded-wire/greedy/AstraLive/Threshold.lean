import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace FoldedWire

variable {E : Type*} [Fintype E]

/-- Weak duality follows pointwise by charging the removed part at u and
the retained part at its own span. -/
private lemma weak (a d : E → ℝ) (B : ℝ)
    (v : E → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ a i) (hB : (∑ i, v i) ≤ B)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ i, min u (d i) * a i) - u * B ≤ ∑ i, d i * (a i - v i) := by
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∑ i, (d i * (a i - v i) + u * v i) := by
      apply sum_le_sum
      intro i _
      have h₁ := mul_le_mul_of_nonneg_right (min_le_right u (d i))
        (sub_nonneg.mpr (hv i).2)
      have h₂ := mul_le_mul_of_nonneg_right (min_le_left u (d i)) (hv i).1
      linarith only [h₁,h₂]
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hu)

/-- Choose the largest span whose upper level set still exceeds the budget. -/
private lemma choose_span (a d : E → ℝ) (B : ℝ) (hb : 0 ≤ B) (ht : B < ∑ i, a i) :
    ∃ j : E, (∑ i, if d j < d i then a i else 0) ≤ B ∧
      B < ∑ i, if d j ≤ d i then a i else 0 := by
  classical
  have nonempty (s : Finset E) (h : B < ∑ i ∈ s, a i) : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    exact h.not_ge hb
  let U := fun i => univ.filter (fun k => d i ≤ d k)
  let T := univ.filter (fun i => B < ∑ k ∈ U i, a k)
  obtain ⟨l,_,hl⟩ := univ.exists_min_image d (nonempty _ ht)
  have hU : U l = univ := by
    ext k
    exact mem_filter.trans (and_iff_left (hl k (mem_univ k)))
  have hT : T.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,by rw [hU]; exact ht⟩⟩
  obtain ⟨j,hj,hmax⟩ := T.exists_max_image d hT
  refine ⟨j,?_,?_⟩
  · rw [← Finset.sum_filter]
    by_contra! h
    obtain ⟨k,hk,hmin⟩ := (univ.filter fun i => d j < d i).exists_min_image d (nonempty _ h)
    have hjk := (mem_filter.mp hk).2
    have he : U k = univ.filter (fun i => d j < d i) := by
      ext i
      constructor
      · intro hi
        exact mem_filter.mpr ⟨mem_univ _,hjk.trans_le (mem_filter.mp hi).2⟩
      · intro hi
        exact mem_filter.mpr ⟨mem_univ _,hmin i hi⟩
    exact hjk.not_ge (hmax k (mem_filter.mpr ⟨mem_univ _,by rw [he]; exact h⟩))
  · rw [← Finset.sum_filter]
    exact (mem_filter.mp hj).2

/-- Interpolate between strict and weak upper level sets. Only points at
the threshold can change when the interpolation parameter varies. -/
private lemma interpolate (a d : E → ℝ) (B t : ℝ) (ha : ∀ e, 0 ≤ a e)
    (hlo : (∑ i, if t < d i then a i else 0) ≤ B)
    (hhi : B < ∑ i, if t ≤ d i then a i else 0) :
    ∃ r : E → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ a i) ∧ (∑ i, r i) = B ∧
      (∑ i, d i * (a i - r i)) = (∑ i, min t (d i) * a i) - t * B := by
  let l := fun i => if t < d i then a i else 0
  let h := fun i => if t ≤ d i then a i else 0
  let Δ := (∑ i, h i) - ∑ i, l i
  have hd : 0 < Δ := sub_pos.mpr (hlo.trans_lt hhi)
  let c := (B - ∑ i, l i) / Δ
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have hc' : c ≤ 1 := (div_le_iff₀ hd).mpr (by
    rw [one_mul]
    exact sub_le_sub (le_of_lt hhi) le_rfl)
  let r := fun i => l i + c * (h i - l i)
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ a i := by
    intro i
    rcases lt_trichotomy t (d i) with hlt | he | hgt
    · simp only [r,h,l,ite_eq_left hlt,ite_eq_left hlt.le,sub_self,mul_zero,add_zero]
      exact ⟨ha i,le_rfl⟩
    · simp only [r,h,l,he,lt_self_iff_false,ite_false,le_refl,ite_true,sub_zero,zero_add]
      exact ⟨mul_nonneg hc (ha i),(mul_le_mul_of_nonneg_right hc' (ha i)).trans (one_mul _).le⟩
    · simp only [r,h,l,ite_eq_right hgt.not_gt,ite_eq_right hgt.not_ge,sub_self,mul_zero,add_zero]
      exact ⟨le_rfl,ha i⟩
  have hsum : (∑ i, r i) = B := by
    simp only [r,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib]
    change (∑ i, l i) + ((B - ∑ i, l i) / Δ) * Δ = B
    rw [div_mul_cancel₀ _ hd.ne',add_sub_cancel]
  refine ⟨r,hr,hsum,?_⟩
  calc
    _ = ∑ i, (min t (d i) * a i - t * r i) := by
      apply sum_congr rfl
      intro i _
      rcases lt_trichotomy t (d i) with hlt | he | hgt
      · simp only [r,h,l,ite_eq_left hlt,ite_eq_left hlt.le,min_eq_left hlt.le]
        ring
      · rw [he,min_self]
        ring
      · simp only [r,h,l,ite_eq_right hgt.not_gt,ite_eq_right hgt.not_ge,min_eq_right hgt.le]
        ring
    _ = _ := by rw [sum_sub_distrib,← Finset.mul_sum,hsum]

end FoldedWire

open FoldedWire in
theorem FoldedWire.threshold
    {E : Type*} [Fintype E]
    (a d : E → ℝ) (B : ℝ) (ha : ∀ e, 0 ≤ a e)
    (hd : ∀ e, 0 ≤ d e) (hb : 0 ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ (t = 0 ∨ ∃ e, d e = t) ∧
      ∃ r : E → ℝ, (∀ e, 0 ≤ r e ∧ r e ≤ a e) ∧ (∑ e, r e) ≤ B ∧
        (∑ e, d e * (a e - r e)) = (∑ e, min t (d e) * a e) - t * B ∧
        ∀ (v : E → ℝ), (∀ e, 0 ≤ v e ∧ v e ≤ a e) → (∑ e, v e) ≤ B →
          ∀ u : ℝ, 0 ≤ u →
            (∑ e, min u (d e) * a e) - u * B ≤ ∑ e, d e * (a e - v e) := by
  rcases le_or_gt (∑ i, a i) B with hall | hsmall
  · refine ⟨0,le_rfl,.inl rfl,a,fun i => ⟨ha i,le_rfl⟩,hall,?_,weak a d B⟩
    have hmin (i : E) : min 0 (d i) = 0 := min_eq_left (hd i)
    simp [hmin]
  · obtain ⟨j,hlo,hhi⟩ := choose_span a d B hb hsmall
    obtain ⟨r,hr,hcost,he⟩ := interpolate a d B (d j) ha hlo hhi
    exact ⟨d j,hd _,.inr ⟨j,rfl⟩,r,hr,hcost.le,he,weak a d B⟩
