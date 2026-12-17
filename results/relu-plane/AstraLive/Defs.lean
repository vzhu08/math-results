import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-! Binary signs, padded three-literal clauses and the map with two outputs. -/
noncomputable section
namespace Plane

abbrev Vars (m k : ℕ) := Fin m ⊕ Fin k
abbrev Lit (m k : ℕ) := Vars m k × Bool
abbrev Clause (m k : ℕ) := Lit m k × Lit m k × Lit m k
abbrev CNF (m k c : ℕ) := Fin c → Clause m k

variable {m k c : ℕ}

def digit (b : Bool) : ℝ := if b then 1 else 0

def literal (x : Vars m k → ℝ) (l : Lit m k) : ℝ :=
  if l.2 then x l.1 else 1 - x l.1

def score (x : Vars m k → ℝ) (l : Clause m k) : ℝ :=
  literal x l.1 + literal x l.2.1 + literal x l.2.2

/-- Fix every universal bit first. A completion satisfies every clause. -/
def trueQ (f : CNF m k c) : Prop :=
  ∀ u : Fin m → Bool, ∃ b : Vars m k → Bool,
    (∀ i, b (.inl i) = u i) ∧ ∀ j, 1 ≤ score (digit ∘ b) (f j)

def ramp (x : ℝ) := min 1 (max 0 x)
def bitCost (x : ℝ) := min 1 (min |x| |x-1|)
def box (l u x : ℝ) := min 1 (max 0 (max (l-x) (x-u)))
def cap (x : ℝ) := min 1 |x|
def count (m k c : ℕ) : ℝ := (m : ℝ) + k + c + 1 + m

def cost (f : CNF m k c) (x : Vars m k → ℝ) (y : Fin (m+1) → ℝ) : ℝ :=
  (∑ i, bitCost (x i)) + (∑ j, box 1 3 (score x (f j))) +
  box 0 1 (y (Fin.last m)) +
  ∑ i : Fin m, cap (2 * y i.castSucc - y i.succ - x (.inl i))

def base (p Y : ℝ) : ℝ := p + 2*Y - 3*max 0 (2*Y - |p|)

def charge (M p : ℝ) := ramp (1-p) + M * ramp (-p) + ramp (p-2)

def height (M w v Y p : ℝ) :=
  base p Y + (w + cap (p-1-v)) - charge M p

def planeMap (f : CNF m k c)
    (z : ℝ × ℝ × (Vars m k → ℝ) × (Fin (m+1) → ℝ)) : ℝ × ℝ :=
  let (p,q,x,y) := z
  let Y := |p| - |q|
  (Y, 2 * height (count m k c) (cost f x y) (y 0) Y p)

end Plane
