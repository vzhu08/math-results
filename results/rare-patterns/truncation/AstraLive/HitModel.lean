import AstraLive.Trials

noncomputable section
open Finset RangeTest
namespace SparseHits

/-- Finite lists use distinct indices, even when two entries have the same support. -/
structure Gates where
  U : Finset ℕ
  I : Finset ℕ
  B : ℕ → Finset ℕ
  p : ℕ → ℝ
  lo : 0 ≤ p
  hi : p ≤ 1
  sub : ∀ i ∈ I, B i ⊆ U

namespace Gates
variable (g : Gates)

def q (i : ℕ) := prob g.p (g.B i)
def mean (s : Finset ℕ) := ∑ i ∈ s, g.q i
def count (s x : Finset ℕ) : ℕ := ∑ i ∈ s, if g.B i ⊆ x then 1 else 0
def moment (s : Finset ℕ) (k : ℕ) := avg g.U g.p fun x => (g.count s x : ℝ)^k
def var (s : Finset ℕ) := g.moment s 2 - (g.mean s)^2
def mass (s : Finset ℕ) (k : ℕ) := avg g.U g.p fun x => if g.count s x = k then 1 else 0
def ext (S : Finset ℕ) := ∑ i ∈ g.I with S ⊆ g.B i, g.q i

open scoped Classical in
def keep (L : ℕ) := g.I.filter fun i =>
  ∀ S ⊆ g.B i, S.Nonempty → g.ext S ≤ L * prob g.p S

def discarded (L : ℕ) := avg g.U g.p fun x =>
  if g.count g.I x = g.count (g.keep L) x then 0 else 1

end Gates
end SparseHits
end
