import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Lean.Elab.Tactic.Omega

namespace ForestMerges

open Multiset

def potential (k : ℕ) (s : Multiset ℕ) : ℕ :=
  (s.map (fun m => min m k)).sum

def charge (k i j : ℕ) : ℕ :=
  if k ≤ i ∧ k ≤ j then 1 else 0

inductive Merges (k : ℕ) (s : Multiset ℕ) : Multiset ℕ → ℕ → Prop where
  | refl : Merges k s s 0
  | step (i j : ℕ) (rest : Multiset ℕ) (b : ℕ)
      (prev : Merges k s (i ::ₘ j ::ₘ rest) b) :
      Merges k s ((i + j) ::ₘ rest) (b + charge k i j)

end ForestMerges
