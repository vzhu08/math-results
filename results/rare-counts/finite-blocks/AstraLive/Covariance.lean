import AstraLive.Variance
import Mathlib.Analysis.Real.Sqrt

open Finset
namespace ReadK
variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]

namespace CovAux
variable (μ : Law J A)

theorem mono {f g : (J → A) → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (Steps.weight_nn μ x)

theorem add (f g : (J → A) → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [Law.avg, mul_add, sum_add_distrib]

theorem sub (f g : (J → A) → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [Law.avg, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : (J → A) → ℝ) :
    μ.avg (fun x => c * f x) = c * μ.avg f := by
  simp only [Law.avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem bounds {f : (J → A) → ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ μ.avg f ∧ μ.avg f ≤ 1 := by
  constructor
  · exact (ProductAux.const μ 0).symm.le.trans (mono μ fun x => (h x).1)
  · exact (mono μ fun x => (h x).2).trans (ProductAux.const μ 1).le

theorem centered (g : (J → A) → ℝ) :
    μ.energy (fun x => g x - μ.avg g) = μ.var g := by
  have h := ProductAux.energy_diff μ ∅ univ (empty_subset _) g
  rw [Steps.proj_full, Steps.proj_empty, show μ.energy (fun _ => μ.avg g) = (μ.avg g)^2
    from ProductAux.const μ _] at h
  exact h.symm

theorem var_nn (g : (J → A) → ℝ) : 0 ≤ μ.var g := by
  rw [← centered]
  exact sum_nonneg fun x _ => mul_nonneg (Steps.weight_nn μ x) (sq_nonneg _)

theorem root_avg {g : (J → A) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    μ.avg (fun x => Real.sqrt (g x)) ≤ Real.sqrt (μ.avg g) := by
  have h := var_nn μ (fun x => Real.sqrt (g x))
  unfold Law.var Law.energy at h
  simp_rw [Real.sq_sqrt (hg _)] at h
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (sub_nonneg.mp h)))

theorem single (f g : (J → A) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |μ.avg (fun x => f x * g x) - μ.avg f * μ.avg g| ≤ Real.sqrt (μ.var g) := by
  let c := μ.avg (fun x => f x * g x) - μ.avg f * μ.avg g
  have eq : μ.avg (fun x => f x * (g x - μ.avg g)) = c := by
    simp only [mul_sub,Law.avg,sum_sub_distrib]
    unfold c Law.avg
    simp [sum_mul,mul_assoc]
  have h : μ.avg (fun x => 2*c*(f x*(g x-μ.avg g))) ≤
      μ.avg (fun x => (g x-μ.avg g)^2 + c^2) := by
    apply mono
    intro x
    have hsq : (f x)^2 ≤ 1 := by nlinarith [(hf x).1,(hf x).2]
    nlinarith only [sq_nonneg (g x-μ.avg g-c*f x),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg c)]
  rw [scale,eq,add,ProductAux.const] at h
  change 2*c*c ≤ μ.energy (fun x => g x-μ.avg g) + c^2 at h
  rw [centered] at h
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (show c^2 ≤ μ.var g by linarith only [h])

theorem conditional (U : Finset J) (f g : (J → A) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hl : Local U f) :
    |μ.avg (fun x => f x*g x) - μ.avg f * μ.avg g| ≤ Real.sqrt (μ.var (μ.proj U g)) := by
  have fixed : μ.proj U f = f := by
    funext x
    have hh (y) : f (mix U x y) = f x := hl _ _ fun j hj => by simp [mix,hj]
    simp only [Law.proj,hh,ProductAux.const]
  have h := single μ f (μ.proj U g) hf
  rw [Steps.mean_proj, ← ProductAux.adjoint, fixed] at h
  exact h

theorem abs_avg (f : (J → A) → ℝ) : |μ.avg f| ≤ μ.avg (fun x => |f x|) := by
  unfold Law.avg
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
    rw [abs_mul, abs_of_nonneg (Steps.weight_nn μ x)])

end CovAux

open CovAux in
theorem covariance {K : Type} [Fintype K] [DecidableEq K]
    (μ : Law J A) (ν : Law K A) (U : (J → A) → Finset K)
    (G H : (J → A) → (K → A) → ℝ)
    (hg : ∀ x y, 0 ≤ G x y ∧ G x y ≤ 1)
    (hl : ∀ x, Local (U x) (G x)) :
    |μ.avg (fun x => ν.avg (fun y => G x y * H x y)) -
      μ.avg (fun x => ν.avg (G x)) * μ.avg (fun x => ν.avg (H x))| ≤
      Real.sqrt (μ.var (fun x => ν.avg (H x))) +
      Real.sqrt (μ.avg (fun x => ν.var (ν.proj (U x) (H x)))) := by
  let a := fun x => ν.avg (G x)
  let b := fun x => ν.avg (H x)
  let c := fun x => ν.avg (fun y => G x y * H x y)
  let V := fun x => ν.var (ν.proj (U x) (H x))
  have h : |μ.avg c - μ.avg (fun x => a x * b x)| ≤ Real.sqrt (μ.avg V) := by
    rw [← CovAux.sub]
    refine (abs_avg μ _).trans ((mono μ ?_).trans (root_avg μ fun _ => var_nn ν _))
    exact fun x => conditional ν (U x) (G x) (H x) (hg x) (hl x)
  have l := single μ a b (fun x => bounds ν (hg x))
  rw [add_comm]
  exact (abs_sub_le (μ.avg c) (μ.avg (fun x => a x * b x)) (μ.avg a * μ.avg b)).trans
    (add_le_add h l)

end ReadK
