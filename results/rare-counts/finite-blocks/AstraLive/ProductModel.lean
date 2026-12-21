import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic

noncomputable section
open Finset
namespace ReadK

structure Law (J A : Type) [Fintype A] where
  p : J → A → ℝ
  nn : ∀ j a, 0 ≤ p j a
  norm : ∀ j, ∑ a, p j a = 1

variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]

def Law.weight (μ : Law J A) (x : J → A) := ∏ j, μ.p j (x j)
def Law.avg (μ : Law J A) (f : (J → A) → ℝ) := ∑ x, μ.weight x * f x
def mix (S : Finset J) (x y : J → A) : J → A := fun j => if j ∈ S then x j else y j
def Law.proj (μ : Law J A) (S : Finset J) (f : (J → A) → ℝ) (x : J → A) :=
  μ.avg fun y => f (mix S x y)
def Law.energy (μ : Law J A) (f : (J → A) → ℝ) := μ.avg fun x => (f x)^2
def Law.var (μ : Law J A) (f : (J → A) → ℝ) := μ.energy f - (μ.avg f)^2
def Local (S : Finset J) (f : (J → A) → ℝ) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

def users (B : I → Finset J) (j : J) := univ.filter fun i => j ∈ B i

def pgf (f : I → (J → A) → ℝ) (z : ℝ) (x : J → A) :=
  ∏ i, (1 - (1-z) * f i x)

end ReadK
end
