import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Combinatorics.SimpleGraph.Finite

/- Local model for the finite question of Mathias, MathOverflow 221066.
   Definition names match the Open Math Agents benchmark statement
   statements/mo-221066.lean, Git blob 56cf84df1ccee0f5ab104abc94996120fef9b1d3.
   See LABEL-CHECKS.md for the separate check against that source. -/
namespace OMA.S_mo_221066
noncomputable section

abbrev Graph (k : ℕ) := SimpleGraph (Fin k)

variable {n : ℕ}

open Classical in
def edges (X : Graph n) : Finset (Sym2 (Fin n)) := SimpleGraph.edgeFinset X

def relabel (σ : Equiv.Perm (Fin n)) (X : Graph n) : Graph n :=
  SimpleGraph.map σ.toEmbedding X

def IsCanonical (label : Graph n → Graph n) : Prop :=
  (∀ X, ∃ σ, label X = relabel σ X) ∧
  (∀ X σ, label (relabel σ X) = label X)

def edgeDifference (X Y : Graph n) : ℕ :=
  Finset.card ((edges X \ edges Y) ∪ (edges Y \ edges X))

def overlap (X Y : Graph n) : ℕ :=
  Finset.card (edges X ∩ edges Y)

def matrixDistance (label : Graph n → Graph n) (X Y : Graph n) :=
  edgeDifference (label X) (label Y)

def editDistance (X Y : Graph n) : ℕ :=
  Finset.inf' Finset.univ Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      edgeDifference (relabel σ.1 X) (relabel σ.2 Y))

def bestOverlap (X Y : Graph n) : ℕ :=
  Finset.sup Finset.univ
    (fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      overlap (relabel σ.1 X) (relabel σ.2 Y))

def iidLaw (μ : PMF (Graph n)) : PMF (Graph n × Graph n) :=
  PMF.bind μ (fun X ↦ PMF.map (Prod.mk X) μ)

def expectedGap (label : Graph n → Graph n) (μ : PMF (Graph n × Graph n)) : ℝ :=
  ∑ z, (μ z).toReal * ((matrixDistance label z.1 z.2 : ℝ) - ↑(editDistance z.1 z.2))

end
end OMA.S_mo_221066
