import AstraLive.Asano
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open Finset
namespace PortDisk
noncomputable section
open scoped Classical
variable {A : Type} [Fintype A]

private theorem gate (a b c d : ℂ) (R : ℝ) (hR : 1 < R)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < R → a+b*u+c*v+d*u*v ≠ 0)
    : a+d ≠ 0 := by
  have hpos : 0 < R := lt_trans zero_lt_one hR
  have hnorm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hne : (R : ℂ) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hnorm]
    exact hpos
  have hscaled : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 →
      a + b*u + (c*(R : ℂ))*v + (d*(R : ℂ))*u*v ≠ 0 := by
    intro u v hu hv
    have hRv : ‖(R : ℂ) * v‖ < R := by
      rw [norm_mul, hnorm]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hv hpos
    intro heq
    apply h u ((R : ℂ) * v) hu hRv
    calc
      a + b*u + c*((R : ℂ)*v) + d*u*((R : ℂ)*v) =
          a + b*u + (c*(R : ℂ))*v + (d*(R : ℂ))*u*v := by ring
      _ = 0 := heq
  have hinv : ‖(R : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, hnorm, inv_eq_one_div, div_lt_iff₀ hpos, one_mul]
    exact hR
  have hfinal := CircuitDisk.contract a b (c*(R : ℂ)) (d*(R : ℂ)) hscaled
    (R : ℂ)⁻¹ hinv
  rw [mul_assoc d (R : ℂ) _, mul_inv_cancel₀ hne, mul_one] at hfinal
  exact hfinal

private def caps (s : Finset A) (x y : A → ℂ)
    (c d : A → Bool) (i : A) : ℂ :=
  if i ∈ s then (if c i = d i then 1 else 0)
  else (if c i then x i else 1) * (if d i then y i else 1)

private def val (F G : (A → Bool) → ℂ) (s : Finset A) (x y : A → ℂ) :=
  ∑ c, ∑ d, F c * G d * ∏ i, caps s x y c d i

private theorem split (F G : (A → Bool) → ℂ) (s : Finset A)
    (x y : A → ℂ) (i : A) (hi : i ∉ s) :
    ∃ a b c d : ℂ,
      (∀ u v, val F G s (Function.update x i u) (Function.update y i v) =
        a+b*u+c*v+d*u*v) ∧ val F G (insert i s) x y = a+d := by
  let W := fun c d => F c * G d * ∏ j ∈ univ.erase i, caps s x y c d j
  let H := fun (p q : Bool) =>
    ∑ c : A → Bool, ∑ d : A → Bool, if c i = p ∧ d i = q then W c d else (0:ℂ)
  have eval (s' : Finset A) (x' y' : A → ℂ)
      (h : ∀ c d j, j ≠ i → caps s' x' y' c d j = caps s x y c d j) :
      val F G s' x' y' = ∑ c, ∑ d, W c d * caps s' x' y' c d i := by
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    rw [← prod_erase_mul _ _ (mem_univ i)]
    unfold W
    rw [← mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => h c d j (mem_erase.mp hj).1
  refine ⟨H false false,H true false,H false true,H true true,?_,?_⟩
  · intro u v
    rw [eval _ _ _ (by intro c d j hj; simp [caps,hj])]
    unfold H
    simp only [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    cases hc : c i <;> cases hd : d i <;> simp [caps,hc,hd,hi,mul_assoc]
  · rw [eval _ _ _ (by intro c d j hj; simp [caps,hj])]
    unfold H
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    cases hc : c i <;> cases hd : d i <;> simp [caps,hc,hd]

theorem dot (F G : (A → Bool) → ℂ) (R : ℝ) (hR : 1 < R)
    (hf : ∀ x : A → ℂ, (∀ i, ‖x i‖ < 1) →
      ∑ c, F c * ∏ i, (if c i then x i else 1) ≠ 0)
    (hg : ∀ y : A → ℂ, (∀ i, ‖y i‖ < R) →
      ∑ c, G c * ∏ i, (if c i then y i else 1) ≠ 0) :
    ∑ c, F c * G c ≠ 0 := by
  have aux (s : Finset A) (x y : A → ℂ)
      (hx : ∀ i, ‖x i‖ < 1) (hy : ∀ i, ‖y i‖ < R) : val F G s x y ≠ 0 := by
    induction s using Finset.induction_on generalizing x y with
    | empty =>
      rw [show val F G ∅ x y = (∑ c, F c * ∏ i, if c i then x i else 1) *
          ∑ d, G d * ∏ i, (if d i then y i else 1) by
        rw [sum_mul]
        apply sum_congr rfl
        intro c _
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        simp only [caps,notMem_empty,ite_false,prod_mul_distrib]
        ring]
      exact mul_ne_zero (hf _ hx) (hg _ hy)
    | @insert i s hi ih =>
      obtain ⟨a,b,c,d,he,e⟩ := split F G s x y i hi
      rw [e]
      refine gate a b c d R hR ?_
      intro u v hu hv
      rw [← he]
      apply ih
      · intro j
        by_cases h : j = i
        · simpa [h] using hu
        simpa [h] using hx j
      · intro j
        by_cases h : j = i
        · simpa [h] using hv
        simpa [h] using hy j
  have last : val F G univ 0 0 = ∑ c, F c * G c := by
    apply sum_congr rfl
    intro c _
    rw [sum_eq_single c]
    · simp [caps]
    · intro d _ hd
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hd)
      rw [prod_eq_zero (mem_univ i) (by simp [caps,hi]),mul_zero]
    · simp
  rw [← last]
  exact aux _ _ _ (by simp) (by simpa using fun _ : A => zero_lt_one.trans hR)

end
end PortDisk
