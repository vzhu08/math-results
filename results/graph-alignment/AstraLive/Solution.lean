import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import AstraLive.Model

namespace AnchorTree

open scoped BigOperators

variable {I : Type*}


variable [Fintype I]

lemma flow_sum_le (x η : ℝ) (w : I → I → ℝ) (b : I → ℝ)
    (S : Finset I) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, (∑ j, w i j) ≤ 1)
    (hb₀ : ∀ i, 0 ≤ b i) (hb₁ : ∀ i, b i ≤ 1 - η) :
    (∑ i ∈ S, r x w b i) ≤ x * v S + (1 - η) * (v S - h w S) := by
  have hin (i : I) :
      (∑ j ∈ S, w j i * b j) ≤ ∑ j, w j i * b j := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => mul_nonneg (hw j i) (hb₀ j))
  have hout (i : I) : (∑ j ∈ S, w i j) ≤ 1 := by
    refine le_trans ?_ (hrow i)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => hw i j)
  calc
    (∑ i ∈ S, r x w b i)
        ≤ ∑ i ∈ S, (x + b i - ∑ j ∈ S, w j i * b j) := by
          unfold r
          exact Finset.sum_le_sum fun i _ => sub_le_sub le_rfl (hin i)
    _ = ∑ i ∈ S, (x + b i - ∑ j ∈ S, w i j * b i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    _ ≤ ∑ i ∈ S, (x + (1 - η) * (1 - ∑ j ∈ S, w i j)) := by
          refine Finset.sum_le_sum ?_
          intro i _
          rw [← Finset.sum_mul]
          have hi := mul_le_mul_of_nonneg_right (hb₁ i)
            (sub_nonneg.mpr (hout i))
          linarith only [hi]
    _ = x * v S + (1 - η) * (v S - h w S) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          simp [v, h, nsmul_eq_mul, mul_comm]

theorem overlap_bound (x α β δ η : ℝ) (w : I → I → ℝ) (b : I → ℝ)
    (S T : Finset I) (a e₁ e₂ : ℝ)
    (_hx : 0 ≤ x) (hα₀ : (1 : ℝ) / 2 < α) (hα₁ : α < 1)
    (hβ : β = 2 * α - 1)
    (hslack : β * (1 + x) ≤ 1 - δ) (hδ : 0 ≤ δ)
    (hη₀ : 0 < η) (_hη₁ : η ≤ 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, (∑ j, w i j) ≤ 1)
    (hforest : ∀ U : Finset I, U.Nonempty → h w U ≤ v U - 1)
    (hb₀ : ∀ i, 0 ≤ b i) (hb₁ : ∀ i, b i ≤ 1 - η)
    (_ha : 0 ≤ a) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (he : 1 ≤ e₁ + e₂)
    (he₁a : e₁ ≤ h w S + a)
    (he₁r : e₁ ≤ h w S + ∑ i ∈ S, r x w b i)
    (he₂a : e₂ ≤ h w T + a)
    (he₂r : e₂ ≤ h w T + ∑ i ∈ T, r x w b i) :
    v S + v T + a - α * (e₁ + e₂) ≥
      1 + min (1 - α) (δ + β * η) := by
  have hv₀ (U : Finset I) : 0 ≤ v U := by
    unfold v
    positivity
  have hβ₀ : 0 ≤ β := by linarith only [hα₀, hβ]
  have side (U : Finset I) (e : ℝ)
      (hea : e ≤ h w U + a)
      (her : e ≤ h w U + ∑ i ∈ U, r x w b i)
      (hp : 0 < e) :
      1 ≤ v U + a - e ∧
      1 + (δ + β * η) ≤ 2 * v U + a - 2 * α * e := by
    rcases Finset.eq_empty_or_nonempty U with rfl | hU
    · have hz : e ≤ 0 := by simpa [h] using her
      exact (not_le_of_gt hp hz).elim
    have hf := hforest U hU
    have hv : 1 ≤ v U := by
      have hc : 1 ≤ U.card := Finset.card_pos.mpr hU
      unfold v
      exact_mod_cast hc
    have hfirst : 1 ≤ v U + a - e := by
      linarith only [hf, hea]
    have hgap : 1 ≤ v U - h w U := by linarith only [hf]
    have hcharge := mul_le_mul_of_nonneg_left hgap hη₀.le
    have hflow := flow_sum_le x η w b U hw hrow hb₀ hb₁
    have hcap : e ≤ (1 + x) * v U - η := by
      linarith only [her, hflow, hcharge]
    have hscaled := mul_le_mul_of_nonneg_left hcap hβ₀
    have hbound := mul_le_mul_of_nonneg_right hslack (hv₀ U)
    have hδv := mul_le_mul_of_nonneg_left hv hδ
    have hsecond : δ + β * η ≤ v U - β * e := by
      linarith only [hscaled, hbound, hδv]
    refine ⟨hfirst, ?_⟩
    calc
      1 + (δ + β * η) ≤ (v U + a - e) + (v U - β * e) :=
        add_le_add hfirst hsecond
      _ = 2 * v U + a - 2 * α * e := by
        rw [hβ]
        ring
  have hs := side S e₁ he₁a he₁r
  have ht := side T e₂ he₂a he₂r
  have hm₁ := min_le_left (1 - α) (δ + β * η)
  have hm₂ := min_le_right (1 - α) (δ + β * η)
  rcases eq_or_lt_of_le he₁ with hz | hp
  · rw [← hz, zero_add] at he ⊢
    have hq : 0 < e₂ := by linarith only [he]
    have hmul := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hα₁.le)
    linarith only [hm₁, (ht hq).1, hmul, hv₀ S]
  rcases eq_or_lt_of_le he₂ with hz | hq
  · rw [← hz, add_zero] at he ⊢
    have hmul := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hα₁.le)
    linarith only [hm₁, (hs hp).1, hmul, hv₀ T]
  linarith only [hm₂, (hs hp).2, (ht hq).2]

end AnchorTree