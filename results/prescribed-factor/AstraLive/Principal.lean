import AstraLive.Defs

namespace Prescribed

/-- Restrict a column first, then use symmetry to recover all remaining columns. -/
theorem principal {V : Type} [Fintype V] {B C E A : V → V → ℕ} {S : Set V}
    (hB : Determines B S) (hC : Simple C) (hE : Simple E)
    (pC : Product B C A) (pE : Product B E A)
    (agree : ∀ i ∈ S, ∀ j ∈ S, C i j = E i j) : C = E := by
  have col (j : V) (h : ∀ i ∈ S, C i j = E i j) (i : V) : C i j = E i j :=
    congrFun (hB (fun a => C a j) (fun a => E a j)
      (fun t => (pC t j).trans (pE t j).symm) h) i
  have first (j : V) (hj : j ∈ S) : ∀ i, C i j = E i j :=
    col j (fun i hi => agree i hi j hj)
  funext i j
  apply col j _ i
  intro k hk
  rw [hC.1 k j, hE.1 k j, first k hk j]

end Prescribed
