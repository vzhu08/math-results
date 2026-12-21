import AstraLive.Marks

open Finset
namespace SparseHits

/-- Expectation of the pth power of the count clipped at K. -/
noncomputable def clip (f : ℕ → ℝ) (K p : ℕ) :=
  (K:ℝ)^p + ∑ k ∈ range K, ((k:ℝ)^p - (K:ℝ)^p) * f k

end SparseHits
