import AstraLive.Threshold

open Finset

namespace FoldedWire

variable {E : Type*} [Fintype E]

private lemma termwise_equal {f g : E → ℝ} (h : ∀ i, f i ≤ g i)
    (hsum : (∑ i, g i) ≤ ∑ i, f i) (i : E) : f i = g i := by
  apply (h i).eq_of_not_lt
  intro hi
  exact hsum.not_gt (sum_lt_sum (fun j _ => h j) ⟨i,mem_univ i,hi⟩)

/-- At the selected threshold charge half of each tied weight. -/
private noncomputable def charge (a d t : ℝ) :=
  if t < d then a else if t = d then a / 2 else 0

private lemma charge_max {a : ℝ} (ha : 0 < a) (d t u : ℝ) :
    min u d * a - u * charge a d t ≤ min t d * a - t * charge a d t := by
  have hu := mul_le_mul_of_nonneg_right (min_le_left u d) ha.le
  have hd := mul_le_mul_of_nonneg_right (min_le_right u d) ha.le
  rcases lt_trichotomy t d with h | h | h
  · rw [charge,ite_eq_left h,min_eq_left h.le]
    linarith only [hu]
  · subst t
    simp only [charge,lt_self_iff_false,ite_false,ite_true,min_self]
    linarith only [hu,hd]
  · rw [charge,ite_eq_right h.not_gt,ite_eq_right h.ne.symm,min_eq_right h.le,
      mul_zero,mul_zero,sub_zero,sub_zero]
    exact hd

/-- Equality in the sum forces equality at the tied coordinate j.
Its positive weight makes d j the only maximizing threshold. -/
private lemma exposed (a d : E → ℝ) (ha : ∀ i, 0 < a i) (j : E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ,
      (∑ i, min (d j) (d i) * a i) - d j * B ≤
        (∑ i, min u (d i) * a i) - u * B → u = d j := by
  let b := fun i => charge (a i) (d i) (d j)
  refine ⟨∑ i, b i,?_,?_⟩
  · apply sum_nonneg
    intro i _
    have hp := ha i
    unfold b charge
    split
    · exact hp.le
    · split
      · exact half_pos hp |>.le
      · exact le_rfl
  intro u hs
  rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,← sum_sub_distrib] at hs
  have he := termwise_equal (fun i => charge_max (ha i) (d i) (d j) u) hs j
  have hhalf : charge (a j) (d j) (d j) = a j / 2 := by simp [charge]
  rw [hhalf,min_self] at he
  have hl := mul_le_mul_of_nonneg_right (min_le_left u (d j)) (ha j).le
  have hr := mul_le_mul_of_nonneg_right (min_le_right u (d j)) (ha j).le
  apply mul_right_cancel₀ (ha j).ne'
  linarith only [he,hl,hr]

end FoldedWire

open FoldedWire in
theorem FoldedWire.attainment
    {E X : Type*} [Fintype E] [Nonempty X]
    (a d : E → ℝ) (ha : ∀ e, 0 < a e) (hd : ∀ e, 0 ≤ d e)
    (span : X → ℝ) (width : X → E → ℝ)
    (hs : ∀ x, 0 ≤ span x)
    (hw : ∀ x e, width x e ≤ min (span x) (d e))
    (zero : ∃ x, span x = 0 ∧ ∀ e, width x e = 0) :
    (∀ B : ℝ, 0 ≤ B → ∃ x : X, ∀ u : ℝ, 0 ≤ u →
      (∑ e, min u (d e) * a e) - u * B ≤
        (∑ e, width x e * a e) - span x * B) ↔
    (∀ j : E, ∃ x : X, span x = d j ∧ ∀ e, width x e = min (d j) (d e)) := by
  constructor
  · intro hall j
    obtain ⟨B,hB,hu⟩ := exposed a d ha j
    obtain ⟨x,hx⟩ := hall B hB
    have hle (i : E) : width x i * a i ≤ min (span x) (d i) * a i :=
      mul_le_mul_of_nonneg_right (hw x i) (ha i).le
    have hspan : span x = d j := hu _ ((hx _ (hd j)).trans
      (sub_le_sub (sum_le_sum (fun i _ => hle i)) le_rfl))
    have hsum : (∑ i, min (span x) (d i) * a i) ≤ ∑ i, width x i * a i := by
      linarith only [hx _ (hs x)]
    refine ⟨x,hspan,?_⟩
    intro i
    rw [← hspan]
    exact mul_right_cancel₀ (ha i).ne' (termwise_equal hle hsum i)
  · intro hall B hB
    obtain ⟨t,_,ht,r,hr,hcost,he,hbound⟩ := threshold a d B (fun i => (ha i).le) hd hB
    have hprof : ∃ x, span x = t ∧ ∀ e, width x e = min t (d e) := by
      rcases ht with rfl | ⟨j,rfl⟩
      · obtain ⟨x,hx,hwx⟩ := zero
        exact ⟨x,hx,fun i => (hwx i).trans (min_eq_left (hd i)).symm⟩
      · exact hall j
    obtain ⟨x,hx,hwx⟩ := hprof
    refine ⟨x,?_⟩
    intro u hu
    simp only [hwx,hx]
    exact (hbound r hr hcost u hu).trans he.le
