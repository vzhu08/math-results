import AstraLive.ProductModel
import Mathlib.Analysis.Real.Sqrt

open Finset
noncomputable section
namespace ReadK

structure Block (J K A I : Type) [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype A] [Fintype I] where
  μ : Law J A
  ν : Law K A
  B : I → Finset J
  D : I → Finset K
  f : I → (J → A) → (K → A) → ℝ
  hx : ∀ i y, Local (B i) (fun x => f i x y)
  hy : ∀ i x, Local (D i) (f i x)
  hi : ∀ i x y, f i x y = 0 ∨ f i x y = 1

namespace Block
variable {J K A I : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype A] [Fintype I]
variable (r : Block J K A I)

def q (i : I) (x : J → A) := r.ν.avg (r.f i x)
def rare (δ : ℝ) (i : I) (x : J → A) (y : K → A) :=
  if r.q i x ≤ δ then r.f i x y else 0
def frequent (τ : ℝ) (i : I) (x : J → A) (y : K → A) :=
  if τ ≤ r.q i x then r.f i x y else 0
def chosen (τ : ℝ) (x : J → A) := univ.filter fun i => τ ≤ r.q i x
def used (τ : ℝ) (x : J → A) := (r.chosen τ x).biUnion r.D
def middle (δ τ : ℝ) := r.μ.avg fun x =>
  ∑ i, if δ < r.q i x ∧ r.q i x < τ then r.q i x else 0
def gen (g : I → (J → A) → (K → A) → ℝ) (z : ℝ) :=
  r.μ.avg fun x => r.ν.avg (pgf (fun i => g i x) z)

end Block
end ReadK
end
