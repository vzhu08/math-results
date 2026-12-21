import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Defs

noncomputable section
namespace VertexSample

abbrev Graph := Finset (Finset ℕ)
abbrev Obs := Graph → ℝ
abbrev Dist := Obs → ℝ

/-- Isolated vertices are absent by construction. A singleton edge is a loop. -/
def verts (G : Graph) : Finset ℕ := G.biUnion id

def induced (G : Graph) (S : Finset ℕ) : Graph := G.filter (· ⊆ S)
def trim (r : ℕ) (G : Graph) : Graph := G.filter (fun e => e.card ≤ r)
def rankLE (r : ℕ) (G : Graph) : Prop := ∀ e ∈ G, e.card ≤ r

def K (p : ℝ) (f : Obs) (G : Graph) : ℝ :=
  ∑ S ∈ (verts G).powerset, p ^ S.card * (1-p) ^ ((verts G).card - S.card) *
    f (induced G S)

def sample (p : ℝ) (μ : Dist) : Dist := fun f => μ (K p f)

def rename (σ : Equiv.Perm ℕ) (G : Graph) : Graph :=
  G.image (fun e => e.image σ)

def InvTest (f : Obs) : Prop := ∀ σ G, f (rename σ G) = f G
def Test (f : Obs) : Prop := InvTest f ∧ ∀ G, |f G| ≤ 1
def tail (m : ℕ) (G : Graph) : ℝ := if m < (verts G).card then 1 else 0

end VertexSample
