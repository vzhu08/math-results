import AstraLive.PalmModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Real
namespace Colour
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

private theorem mean_order {u v : Ω → ℝ} (h : ∀ x, u x ≤ v x) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem mean_add (u v : Ω → ℝ) :
    avg (fun x => u x + v x) = avg u + avg v := by
  simp only [avg,sum_add_distrib,add_div]

private theorem mean_sub (u v : Ω → ℝ) :
    avg (fun x => u x - v x) = avg u - avg v := by
  simp only [avg,sum_sub_distrib,sub_div]

private theorem mean_scaled (c : ℝ) (u : Ω → ℝ) :
    avg (fun x => c * u x) = c * avg u := by
  simp only [avg,← mul_sum,mul_div_assoc]

omit [DecidableEq I] in
private theorem mean_sum (S : Finset I) (v : I → Ω → ℝ) :
    avg (fun x => ∑ j ∈ S, v j x) = ∑ j ∈ S, avg (v j) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

variable [Nonempty Ω]

private theorem mean_interval (u : Ω → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    0 ≤ avg u ∧ avg u ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun x _ => (hu x).1) (Nat.cast_nonneg _),?_⟩
  have h : (∑ x, u x) ≤ ∑ _ : Ω, (1:ℝ) := sum_le_sum fun x _ => (hu x).2
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := Ω)) : (0:ℝ) < Fintype.card Ω)).mpr
  simpa using h

private theorem replace_scalar (q a b : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hb : 0 ≤ b ∧ b ≤ 1) :
    a + q * (b - a) ≤ exp (-q) * (a + q * b) + q^2 := by
  have e : 1 - q ≤ exp (-q) := by linarith only [add_one_le_exp (-q)]
  have h₀ := mul_le_mul_of_nonneg_right e ha
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hq) hb.1
  have h₂ := mul_le_of_le_one_right (sq_nonneg q) hb.2
  linarith only [h₀,h₁,h₂]

theorem replace_one (X : Ω → Finset I) (force : I → Ω → Ω) (q : I → ℝ)
    (hp : Palm X force q) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (S : Finset I) (i : I) (hi : i ∉ S) (F : Finset I → ℝ)
    (hf : ∀ T, 0 ≤ F T ∧ F T ≤ 1) :
    avg (fun x => F (X x ∩ insert i S)) ≤
      exp (-q i) * (avg (fun x => F (X x ∩ S)) +
        q i * avg (fun x => F (insert i (X x ∩ S)))) +
      (q i)^2 + 2 * ∑ j ∈ S, discrepancy X force q i j := by
  let u := fun x => F (X x ∩ S)
  let v := fun x => F (insert i (X x ∩ S))
  let d := fun x => v x - u x
  let change := fun j x => if (j ∈ X x ↔ j ∈ X (force i x)) then (0:ℝ) else 1
  have split : avg (fun x => F (X x ∩ insert i S)) =
      avg u + q i * avg (fun x => d (force i x)) := by
    rw [← hp i d,← mean_add]
    congr 1
    funext x
    by_cases h : i ∈ X x
    · have he : X x ∩ insert i S = insert i (X x ∩ S) := by
        ext j
        by_cases hj : j = i <;> simp [hj,h]
      simp [he,h,d,u,v]
    · have he : X x ∩ insert i S = X x ∩ S := by
        ext j
        by_cases hj : j = i <;> simp [hj,h]
      simp [he,h,u]
  have hchange (j : I) (x : Ω) : 0 ≤ change j x := by
    unfold change
    split <;> simp
  have cost (x : Ω) : d (force i x) ≤ d x + 2 * ∑ j ∈ S, change j x := by
    by_cases h : X x ∩ S = X (force i x) ∩ S
    · have he : d x = d (force i x) := by simp only [d,u,v,h]
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (sum_nonneg fun j _ => hchange j x))
    have hw : ∃ j ∈ S, ¬ (j ∈ X x ↔ j ∈ X (force i x)) := by
      by_contra! hn
      apply h
      ext j
      by_cases hj : j ∈ S
      · simp [hj,hn j hj]
      · simp [hj]
    obtain ⟨j,hj,hj'⟩ := hw
    have h₁ : 1 ≤ ∑ j ∈ S, change j x := by
      have hle := single_le_sum (s := S) (f := fun k => change k x)
        (fun k _ => hchange k x) hj
      simpa only [change,hj',ite_false] using hle
    have hu (y : Ω) : 0 ≤ u y ∧ u y ≤ 1 := hf _
    have hv (y : Ω) : 0 ≤ v y ∧ v y ≤ 1 := hf _
    unfold d
    linarith only [h₁,(hu x).2,(hv x).1,(hu (force i x)).1,(hv (force i x)).2]
  have hm := mean_order cost
  rw [mean_add,mean_scaled,mean_sum S change,show avg d = avg v - avg u from mean_sub v u] at hm
  have he : (∑ j ∈ S, discrepancy X force q i j) =
      q i * ∑ j ∈ S, avg (change j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := by rintro rfl; exact hi hj
    simp only [discrepancy,hne,ite_false,change]
  rw [split,he]
  change avg u + q i * _ ≤ exp (-q i) * (avg u + q i * avg v) + _ + _
  have hs := replace_scalar (q i) (avg u) (avg v) (hq i).1
    (mean_interval u (fun _ => hf _)).1 (mean_interval v (fun _ => hf _))
  linarith only [hs,mul_le_mul_of_nonneg_left hm (hq i).1]

end Colour
