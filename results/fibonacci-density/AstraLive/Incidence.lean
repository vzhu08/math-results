import AstraLive.Lacunary

namespace FibSums.Lacunary

open Finset
noncomputable section

open scoped Classical

/-- Count ordered pairs, including the diagonal whenever eligible.
The injective map f permits either y or −y. -/
def hits (B : Finset ℝ) (f : ℝ → ℝ) (D : Set ℝ) :=
  (B ×ˢ B).filter fun p => p.1 + f p.2 ∈ D

def close (u : ℕ → ℝ) (K : ℕ) : Set ℝ :=
  {d | ∃ i j : ℕ, i ≤ j ∧ j < i+K ∧ (d = u j + u i ∨ (i < j ∧ d = u j - u i))}

end
end FibSums.Lacunary
