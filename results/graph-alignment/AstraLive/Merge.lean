import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Lean.Elab.Tactic.Omega
import AstraLive.MergeModel

namespace ForestMerges

open Multiset

private theorem potential_cons (k a : ℕ) (r : Multiset ℕ) :
    potential k (a ::ₘ r) = min a k + potential k r := by
  simp only [potential, Multiset.map_cons, Multiset.sum_cons]

private theorem potential_le_sum (k : ℕ) (s : Multiset ℕ) :
    potential k s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [potential]
  | cons a r ih =>
    rw [potential_cons, Multiset.sum_cons]
    exact Nat.add_le_add (min_le_left a k) ih

private theorem step_bound (k i j : ℕ) :
    charge k i j * k + min (i + j) k ≤ min i k + min j k := by
  unfold charge
  split
  · rw [Nat.one_mul]
    omega
  · rw [Nat.zero_mul]
    omega

theorem loss_bound {k : ℕ} (_hk : 1 ≤ k)
    {s t : Multiset ℕ} {b : ℕ} (h : Merges k s t b) :
    b * k + potential k t ≤ potential k s ∧ b * k ≤ s.sum := by
  have bound : b * k + potential k t ≤ potential k s := by
    induction h with
    | refl => simp
    | step i j rest b _ ih =>
      rw [Nat.add_mul, potential_cons]
      rw [potential_cons, potential_cons] at ih
      have hstep := step_bound k i j
      omega
  exact ⟨bound, le_trans (Nat.le_add_right _ _)
    (le_trans bound (potential_le_sum k s))⟩

end ForestMerges
