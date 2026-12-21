import AstraLive.HitModel

noncomputable section
open Finset RangeTest Real Filter Topology
namespace SparseHits

/-- Countable joint law of the gates and marks. Only the gates must be independent. -/
structure Sample extends Gates where
  w : ℕ → ℝ
  nonneg : ∀ a, 0 ≤ w a
  total : HasSum w 1
  gates : ℕ → Finset ℕ
  Z : ℕ → ℕ → ℕ
  pos : ∀ a, ∀ i ∈ I, B i ⊆ gates a → 1 ≤ Z a i
  marginal : ∀ f : Finset ℕ → ℝ, HasSum (fun a => w a * f (gates a)) (avg U p f)

namespace Sample
variable (s : Sample)

def T (a : ℕ) : ℕ := ∑ i ∈ s.I, if s.B i ⊆ s.gates a then s.Z a i else 0
def badCount (J : Finset ℕ) (a : ℕ) : ℕ :=
  ∑ i ∈ J, if s.B i ⊆ s.gates a ∧ 1 < s.Z a i then 1 else 0
def bad (J : Finset ℕ) := ∑' a, s.w a * (s.badCount J a : ℝ)
def pmf (k : ℕ) := ∑' a, s.w a * (if s.T a = k then (1:ℝ) else 0)

end Sample

def poi (t : ℝ) (k : ℕ) := exp (-t) * (t^k / (k.factorial : ℝ))

/-- First let the instance size tend to infinity at fixed L, then let L tend to infinity. -/
def iter : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

end SparseHits
end
