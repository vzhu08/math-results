import AstraLive.Product
import Mathlib.Tactic.Linarith

open Finset
namespace ReadK
variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]

namespace Steps
variable (μ : Law J A)

omit [DecidableEq J] in
theorem weight_nn (x : J → A) : 0 ≤ μ.weight x := prod_nonneg fun j _ => μ.nn j _

theorem proj_empty (f : (J → A) → ℝ) : μ.proj ∅ f = fun _ => μ.avg f := by
  funext x
  have h (y : J → A) : mix ∅ x y = y := by funext i; simp [mix]
  simp only [Law.proj, h]

theorem proj_full (f : (J → A) → ℝ) : μ.proj univ f = f := by
  funext x
  have h (y : J → A) : mix univ x y = x := by funext i; simp [mix]
  simp only [Law.proj, h, ProductAux.const]

theorem mean_proj (S : Finset J) (f : (J → A) → ℝ) : μ.avg (μ.proj S f) = μ.avg f := by
  have h := ProductAux.adjoint μ S f (fun _ => 1)
  have hc : μ.proj S (fun _ => 1) = fun _ => 1 := by
    funext x
    exact ProductAux.const μ 1
  simp only [hc, mul_one] at h
  exact h

theorem proj_sum {ι : Type} (S : Finset J) (D : Finset ι)
    (w : ι → (J → A) → ℝ) (x : J → A) :
    μ.proj S (fun y => ∑ i ∈ D, w i y) x = ∑ i ∈ D, μ.proj S (w i) x := by
  simp only [Law.proj, Law.avg, mul_sum]
  rw [sum_comm]

theorem ignore {B : Finset J} {j : J} {f : (J → A) → ℝ}
    (h : Local B f) (hj : j ∉ B) (S : Finset J) :
    μ.proj (insert j S) f = μ.proj S f := by
  funext x
  unfold Law.proj
  congr 1
  funext y
  apply h
  intro i hi
  have ne : i ≠ j := fun he => hj (he ▸ hi)
  simp [mix, ne]

theorem cs {ι : Type} {D B : Finset ι} {k : ℕ} (h : D ⊆ B)
    (hc : D.card ≤ k) (w : ι → ℝ) :
    (∑ i ∈ D, w i)^2 ≤ (k:ℝ) * ∑ i ∈ B, (w i)^2 := by
  have c := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  exact c.trans (mul_le_mul (Nat.cast_le.mpr hc)
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg _))
    (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- Sum one-coordinate square bounds by nested projection orthogonality. -/
theorem telescope {ι : Type} (S : Finset J) (f : (J → A) → ℝ)
    (D : Finset ι) (w : ι → (J → A) → ℝ) (k : ℕ)
    (h : ∀ (T : Finset J) (j : J), j ∉ T → ∀ x,
      (μ.proj (insert j T) f x - μ.proj T f x)^2 ≤
        (k:ℝ) * ∑ i ∈ D, (μ.proj (insert j T) (w i) x - μ.proj T (w i) x)^2) :
    μ.var (μ.proj S f) ≤ (k:ℝ) * ∑ i ∈ D, μ.var (μ.proj S (w i)) := by
  simp only [Law.var, mean_proj]
  induction S using Finset.induction_on with
  | empty =>
    simp only [proj_empty, Law.energy, ProductAux.const, sub_self, sum_const_zero, mul_zero, le_refl]
  | @insert j T hj ih =>
    have inc :
        μ.energy (μ.proj (insert j T) f) - μ.energy (μ.proj T f) ≤
          (k:ℝ) * ∑ i ∈ D, (μ.energy (μ.proj (insert j T) (w i)) - μ.energy (μ.proj T (w i))) := by
      simp_rw [ProductAux.energy_diff μ T _ (subset_insert j T)]
      simp only [Law.energy, Law.avg]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h T j hj x) (weight_nn μ x)
    simp only [sum_sub_distrib] at inc ih ⊢
    linarith only [ih, inc]

end Steps

theorem reuse_variance (μ : Law J A) (B : I → Finset J) (k : ℕ)
    (hk : ∀ j, (users B j).card ≤ k) (b : I → (J → A) → ℝ)
    (hb : ∀ i, Local (B i) (b i)) :
    μ.var (fun x => ∑ i, b i x) ≤ k * ∑ i, μ.var (b i) := by
  have h := Steps.telescope μ univ (fun x => ∑ i, b i x) univ b k
  simp only [Steps.proj_full] at h
  apply h
  intro T j _ x
  let w (i : I) := μ.proj (insert j T) (b i) x - μ.proj T (b i) x
  have eq : (∑ i, w i) = ∑ i ∈ users B j, w i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hj : j ∉ B i := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact sub_eq_zero.mpr (congrFun (Steps.ignore μ (hb i) hj T) x)
  rw [Steps.proj_sum, Steps.proj_sum, ← sum_sub_distrib, eq]
  exact Steps.cs (subset_univ _) (hk j) w

end ReadK
