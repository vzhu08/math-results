import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Module.LinearMap.Basic

noncomputable section

namespace LogObstruction

variable {𝕜 V : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Formal coefficients of the identity R T = K after composing T and K
on the right by the inverse of the constant term of T. The first index
is the order in the parameter, the second is the logarithmic degree.
A is the regular part of T above order zero and B its single log part.
In the tableau application the left test vector includes the reversal. -/
structure Expansion (𝕜 V : Type) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] where
  d : ℕ
  hd : 0 < d
  o : V
  e : V
  h : V → 𝕜
  v : V → 𝕜
  A : ℕ → V → V
  B : ℕ → V → V
  K : ℕ → ℕ → V → V → 𝕜
  R : ℕ → ℕ → V → V →ₗ[𝕜] 𝕜
  identity : ∀ n j x y,
    R n j x y +
      (∑ i ∈ Finset.range n, R (n-(i+1)) j x (A (i+1) y)) +
      (if j = 0 then 0 else
        ∑ i ∈ Finset.range n, R (n-(i+1)) (j-1) x (B (i+1) y)) =
      K n j x y
  k_many : ∀ n j x y, 2 ≤ j → K n j x y = 0
  k_low : ∀ n x y, n < d → K n 1 x y = 0
  b_low : ∀ i y, i < d → B i y = 0
  k_first : ∀ x y, K d 1 x y = h x * v y
  b_first : ∀ y, B d y = v y • e
  symm : ∀ x y, R d 1 x y = R d 1 y x
  detected : ∃ y, v y ≠ 0
  at_origin : h o - R 0 0 o e ≠ 0
  coupling : h e - R 0 0 e e ≠ 0

def scalar (X : Expansion 𝕜 V) (n j : ℕ) : 𝕜 := X.R n j X.o X.o

/-- Coefficient of t^n (log t)^j after applying the Euler derivative. -/
def theta (f : ℕ → ℕ → 𝕜) (n j : ℕ) : 𝕜 :=
  (n : 𝕜) * f n j + ((j+1 : ℕ) : 𝕜) * f n (j+1)

/-- The coefficient equations for the operator ∑ t^i P_i(theta).
No common degree bound on the polynomials is needed. -/
def Annihilates (P : ℕ → Polynomial 𝕜) (f : ℕ → ℕ → 𝕜) : Prop :=
  ∀ n j, (∑ i ∈ Finset.range (n+1),
    ∑ k ∈ (P i).support, (P i).coeff k * (theta^[k] f) (n-i) j) = 0

end LogObstruction
