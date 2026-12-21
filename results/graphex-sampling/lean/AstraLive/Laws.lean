import AstraLive.Model
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section
open Filter
namespace VertexSample

/-- A bounded observable of the unlabelled graph. -/
def Bdd (f : Obs) : Prop := InvTest f ∧ ∃ C : ℝ, ∀ G, |f G| ≤ C

/-- A probability law in the expectation representation. Only its values
on bounded invariant tests are used. Comparison with all real coefficients
expresses positivity and linearity (apply both signs to get equality).
Tightness in order rules out mass at infinity. There are finitely many
unlabelled graphs of each order. No empty edges are allowed in the support. -/
structure Law (μ : Dist) : Prop where
  const : ∀ c : ℝ, μ (fun _ => c) = c
  compare : ∀ {f g h : Obs}, Bdd f → Bdd g → Bdd h → ∀ c : ℝ,
    (∀ G : Graph, ∅ ∉ G → f G ≤ g G + c * h G) → μ f ≤ μ g + c * μ h
  tight : ∀ ε : ℝ, 0 < ε → ∃ m, μ (tail m) ≤ ε

def Same (μ ν : Dist) : Prop := ∀ f, Bdd f → μ f = ν f

def project (r : ℕ) (μ : Dist) : Dist := fun f => μ (fun G => f (trim r G))
def Ranked (r : ℕ) (μ : Dist) : Prop := Same (project r μ) μ

/-- Total variation convergence, uniformly on each ball of invariant tests.
Radius one gives twice the usual total variation distance. -/
def TV (a : ℕ → Dist) (μ : Dist) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ f : Obs, InvTest f → (∀ G, |f G| ≤ C) → |a n f - μ f| ≤ ε

def large (r : ℕ) (G : Graph) : ℝ := by
  classical
  exact if rankLE r G then 0 else 1

def TightRank (a : ℕ → Dist) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, ∀ᶠ n in atTop, a n (large r) ≤ ε

/-- Finite-window laws in the sampling formulation of GP convergence.
The restriction rule uses the actual vertex-sampling kernel. -/
structure Family (a : ℝ → Dist) : Prop where
  prob : ∀ t, 0 < t → Law (a t)
  graph : ∀ t, 0 < t → Ranked 2 (a t)
  restrict : ∀ s t, 0 < s → s ≤ t → Same (sample (s/t) (a t)) (a s)

end VertexSample
