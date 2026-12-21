import AstraLive.Variance
import Mathlib.Analysis.Real.Sqrt

open Finset
namespace ReadK
variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]

private theorem centered (μ : Law J A) (b : (J → A) → ℝ) :
    μ.energy (fun x => b x - μ.avg b) = μ.var b := by
  have h := ProductAux.energy_diff μ ∅ univ (empty_subset _) b
  rw [Steps.proj_full, Steps.proj_empty] at h
  have hc : μ.energy (fun _ => μ.avg b) = (μ.avg b)^2 := ProductAux.const μ _
  rw [hc] at h
  exact h.symm

private theorem avg_sums (μ : Law J A) (b : I → (J → A) → ℝ) :
    μ.avg (fun x => ∑ i, b i x) = ∑ i, μ.avg (b i) := by
  simp only [Law.avg,mul_sum]
  rw [sum_comm]

private theorem split_spending (μ : Law J A) (a b : I → (J → A) → ℝ) :
    μ.avg (fun x => ∑ j, a j x * b j x) =
      (∑ j, μ.avg (a j) * μ.avg (b j)) +
      ∑ j, μ.avg (fun x => a j x * (b j x - μ.avg (b j))) := by
  rw [avg_sums μ (fun j x => a j x * b j x), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  let m := μ.avg (b j)
  change μ.avg (fun x => a j x * b j x) =
    μ.avg (a j) * m + μ.avg (fun x => a j x * (b j x - m))
  unfold Law.avg
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  ring

/-- Cauchy on the joint index of the selected label and input draw. -/
private theorem spend_cs (μ : Law J A) (a b : I → (J → A) → ℝ) :
    (∑ j, μ.avg (fun x => a j x * b j x))^2 ≤
      (∑ j, μ.energy (a j)) * (∑ j, μ.energy (b j)) := by
  let D : Finset (I × (J → A)) := univ ×ˢ univ
  let v := fun (c : I → (J → A) → ℝ) (t : I × (J → A)) =>
    Real.sqrt (μ.weight t.2) * c t.1 t.2
  have inner (f g : I → (J → A) → ℝ) :
      (∑ t ∈ D, v f t * v g t) = ∑ j, μ.avg (fun x => f j x * g j x) := by
    unfold D
    rw [sum_product]
    refine sum_congr rfl fun j _ => ?_
    refine sum_congr rfl fun x _ => ?_
    dsimp only [v]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (Steps.weight_nn μ x)]
  have h := sum_mul_sq_le_sq_mul_sq D (v a) (v b)
  simpa only [Law.energy,sq,inner] using h

private theorem bounded_var (μ : Law J A) (f : (J → A) → ℝ) (δ : ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ δ) :
    μ.var f ≤ δ * μ.avg f := by
  refine le_trans (sub_le_self (μ.energy f) (sq_nonneg (μ.avg f))) ?_
  unfold Law.energy Law.avg
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  dsimp only
  rw [mul_left_comm δ,sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h x).2 (h x).1) (Steps.weight_nn μ x)

theorem selection (μ : Law J A) (B : I → Finset J) (k : ℕ)
    (hk : ∀ j, (users B j).card ≤ k) (α δ τ M : ℝ)
    (ha : 0 ≤ α) (hd : 0 ≤ δ) (ht : 0 < τ) (hM : 0 ≤ M)
    (a : I → (J → A) → ℝ) (w : I → I → (J → A) → ℝ)
    (hai : ∀ j x, a j x = 0 ∨ a j x = 1)
    (haj : ∀ j, μ.avg (a j) ≤ α / τ)
    (hat : (∑ j, μ.avg (a j)) ≤ M / τ)
    (hw : ∀ i j x, 0 ≤ w i j x ∧ w i j x ≤ δ)
    (hl : ∀ i j, Local (B i) (w i j))
    (hs : (∑ j, ∑ i, μ.avg (w i j)) ≤ k * M) :
    μ.avg (fun x => ∑ j, a j x * ∑ i, w i j x) ≤
      k * M * (α / τ + Real.sqrt (δ / τ)) := by
  let b := fun j x => ∑ i, w i j x
  let c := fun j x => b j x - μ.avg (b j)
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hb (j : I) : μ.avg (b j) = ∑ i, μ.avg (w i j) :=
    avg_sums μ (fun i => w i j)
  have hb0 (j : I) : 0 ≤ μ.avg (b j) :=
    sum_nonneg fun x _ => mul_nonneg (Steps.weight_nn μ x)
      (sum_nonneg fun i _ => (hw i j x).1)
  have htots : (∑ j, μ.avg (b j)) ≤ k * M := by
    simp only [hb]
    exact hs
  have he (j : I) : μ.energy (c j) ≤ k * (δ * μ.avg (b j)) := by
    rw [show μ.energy (c j) = μ.var (b j) from centered μ (b j),hb]
    refine le_trans (reuse_variance μ B k hk (fun i => w i j) (fun i => hl i j))
      (mul_le_mul_of_nonneg_left ?_ hk0)
    rw [mul_sum]
    exact sum_le_sum fun i _ => bounded_var μ _ δ (hw i j)
  have hb2 : (∑ j, μ.energy (c j)) ≤ k * (δ * (k * M)) := by
    refine (sum_le_sum (s := univ) fun j _ => he j).trans ?_
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htots hd) hk0
  have ha2 : (∑ j, μ.energy (a j)) ≤ M / τ := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hat
    intro j _
    unfold Law.energy
    congr 1
    funext x
    rcases hai j x with h | h <;> simp [h]
  change μ.avg (fun x => ∑ j, a j x * b j x) ≤ _
  rw [split_spending μ a b,mul_add]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right htots (div_nonneg ha ht.le))
    rw [sum_mul]
    exact sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_right (haj j) (hb0 j)).trans_eq (mul_comm _ _)
  · have h0 : 0 ≤ ∑ j, μ.energy (c j) :=
      sum_nonneg fun j _ => sum_nonneg fun x _ =>
        mul_nonneg (Steps.weight_nn μ x) (sq_nonneg _)
    have h := (spend_cs μ a c).trans
      (mul_le_mul ha2 hb2 h0 (div_nonneg hM ht.le))
    have hsq : M / τ * ((k:ℝ) * (δ * (k * M))) =
        (k * M * Real.sqrt (δ / τ))^2 := by
      rw [mul_pow,Real.sq_sqrt (div_nonneg hd ht.le)]
      ring
    rw [hsq] at h
    exact le_of_sq_le_sq h (mul_nonneg (mul_nonneg hk0 hM) (Real.sqrt_nonneg _))

end ReadK
