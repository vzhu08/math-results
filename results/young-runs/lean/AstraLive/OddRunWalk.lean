import AstraLive.OddRunTableaux
import Mathlib.Data.Int.Basic

namespace YoungRuns

abbrev LatticePoint := ℤ × ℤ

/-- Number of visits to a row in the first `m` letters. -/
def rowVisits {n : ℕ} (w : Label n → Row) (r : Row) (m : ℕ) : ℕ :=
  ((rowFiber w r).filter fun k => k.val < m).card

/-- Two consecutive gaps between the three row counts. -/
def pathOfWord {n : ℕ} (w : Label n → Row) (m : ℕ) : LatticePoint :=
  ((rowVisits w 0 m : ℤ) - rowVisits w 1 m, (rowVisits w 1 m : ℤ) - rowVisits w 2 m)

def direction (r : Row) : LatticePoint :=
  if r = 0 then (1, 0) else if r = 1 then (-1, 1) else (0, -1)

/-- Odd-run excursions described by their sequence of step directions. -/
def OddExcursion (n : ℕ) :=
  { w : Label n → Row //
    pathOfWord w (3 * n) = (0, 0) ∧
    (∀ m ≤ 3 * n, 0 ≤ (pathOfWord w m).1 ∧ 0 ≤ (pathOfWord w m).2) ∧
    OddRuns w }

noncomputable instance (n : ℕ) : Fintype (OddExcursion n) := by
  classical
  unfold OddExcursion
  exact Subtype.fintype _

end YoungRuns
