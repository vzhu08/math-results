import AstraLive.ProductModel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

open Finset
namespace ReadK
variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]


namespace ProductAux

variable (μ : Law J A)

theorem const (c : ℝ) : μ.avg (fun _ => c) = c := by
  unfold Law.avg Law.weight
  rw [← sum_mul, ← Fintype.prod_sum μ.p]
  simp [μ.norm]

omit [Fintype J] [Fintype A] in
theorem mix_twice (S : Finset J) (x y : J → A) :
    mix S (mix S x y) (mix S y x) = x := by
  funext j
  by_cases h : j ∈ S <;> simp [mix, h]

theorem pair_weight (S : Finset J) (x y : J → A) :
    μ.weight (mix S x y) * μ.weight (mix S y x) = μ.weight x * μ.weight y := by
  unfold Law.weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j ∈ S <;> simp [mix, h, mul_comm]

/-- Interchange the coordinates outside S between two independent draws. -/
theorem swap (S : Finset J) (F : (J → A) → (J → A) → ℝ) :
    μ.avg (fun x => μ.avg (fun y => F (mix S x y) (mix S y x))) =
      μ.avg (fun x => μ.avg (fun y => F x y)) := by
  let e : ((J → A) × (J → A)) → ((J → A) × (J → A)) :=
    fun p => (mix S p.1 p.2, mix S p.2 p.1)
  have invol : Function.Involutive e := by
    rintro ⟨x, y⟩
    simp [e, mix_twice]
  simp only [Law.avg, mul_sum, ← mul_assoc]
  rw [← sum_product', ← sum_product']
  refine Fintype.sum_equiv (invol.toPerm e) _ _ ?_
  rintro ⟨x, y⟩
  change μ.weight x * μ.weight y * F (mix S x y) (mix S y x) =
    μ.weight (mix S x y) * μ.weight (mix S y x) * F (mix S x y) (mix S y x)
  rw [pair_weight]

theorem tower (S T : Finset J) (f : (J → A) → ℝ) :
    μ.proj S (μ.proj T f) = μ.proj (S ∩ T) f := by
  funext x
  have mix_inter (y z : J → A) :
      mix T (mix S x y) z = mix (S ∩ T) x (mix T y z) := by
    funext j
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [mix, hs, ht]
  unfold Law.proj
  simp_rw [mix_inter]
  rw [swap μ T (fun y _ => f (mix (S ∩ T) x y))]
  simp_rw [const]

theorem adjoint (S : Finset J) (f g : (J → A) → ℝ) :
    μ.avg (fun x => μ.proj S f x * g x) = μ.avg (fun x => f x * μ.proj S g x) := by
  have hs := swap μ S (fun x y => f x * g (mix S x y))
  simp only [mix_twice, Law.avg, ← mul_assoc] at hs
  unfold Law.proj Law.avg
  simp only [sum_mul, mul_sum]
  simp only [mul_sum] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  · apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring

theorem energy_diff (S T : Finset J) (h : S ⊆ T) (f : (J → A) → ℝ) :
    μ.energy (μ.proj T f) - μ.energy (μ.proj S f) =
      μ.energy (fun x => μ.proj T f x - μ.proj S f x) := by
  have cross : μ.avg (fun x => μ.proj T f x * μ.proj S f x) = μ.energy (μ.proj S f) := by
    rw [← adjoint μ S (μ.proj T f) f, tower μ S T, inter_eq_left.mpr h]
    have hp := adjoint μ S (μ.proj S f) f
    rw [tower μ S S, inter_self] at hp
    simpa [Law.energy, pow_two] using hp
  have hexpand : μ.energy (fun x => μ.proj T f x - μ.proj S f x) =
      μ.energy (μ.proj T f) + μ.energy (μ.proj S f) -
      2 * μ.avg (fun x => μ.proj T f x * μ.proj S f x) := by
    unfold Law.energy Law.avg
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [hexpand, cross]
  ring

end ProductAux

theorem product (μ : Law J A) :
    (∀ c : ℝ, μ.avg (fun _ => c) = c) ∧
    (∀ (S T : Finset J) (f : (J → A) → ℝ), μ.proj S (μ.proj T f) = μ.proj (S ∩ T) f) ∧
    (∀ (S : Finset J) (f g : (J → A) → ℝ),
      μ.avg (fun x => μ.proj S f x * g x) = μ.avg (fun x => f x * μ.proj S g x)) ∧
    (∀ (S T : Finset J), S ⊆ T → ∀ f : (J → A) → ℝ,
      μ.energy (μ.proj T f) - μ.energy (μ.proj S f) =
        μ.energy (fun x => μ.proj T f x - μ.proj S f x)) :=
  ⟨ProductAux.const μ, ProductAux.tower μ, ProductAux.adjoint μ, ProductAux.energy_diff μ⟩

end ReadK
