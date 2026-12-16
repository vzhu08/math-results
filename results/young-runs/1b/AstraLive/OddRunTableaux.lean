import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

namespace YoungRuns

abbrev Row := Fin 3
abbrev Label (n : ℕ) := Fin (3 * n)
abbrev Cell (n : ℕ) := Row × Fin n

/-- A maximal interval of length `len` contained in a subset of the labels.
Labels are numbered from zero. -/
def IsRun {n : ℕ} (inRow : Label n → Prop) (start len : ℕ) : Prop :=
  0 < len ∧ start + len ≤ 3 * n ∧
  (∀ k : Label n, start ≤ k.val → k.val < start + len → inRow k) ∧
  (∀ k : Label n, k.val + 1 = start → ¬ inRow k) ∧
  (∀ k : Label n, k.val = start + len → ¬ inRow k)

def OddRuns {n : ℕ} (rowOf : Label n → Row) : Prop :=
  ∀ row start len, IsRun (fun k => rowOf k = row) start len → Odd len

/-- The literal rectangular tableau, using a bijection for its entries. -/
def OddTableau (n : ℕ) :=
  { e : Cell n ≃ Label n //
    (∀ r, StrictMono fun c => e (r, c)) ∧
    (∀ c, StrictMono fun r => e (r, c)) ∧
    OddRuns (fun k => (e.symm k).1) }

def rowFiber {n : ℕ} (w : Label n → Row) (r : Row) : Finset (Label n) :=
  Finset.univ.filter fun k => w k = r

def prefixCount {n : ℕ} (w : Label n → Row) (r : Row) (k : Label n) : ℕ :=
  ((rowFiber w r).filter (· ≤ k)).card

/-- The row-letter word of a tableau must have equal total counts, and the
three row counts are weakly decreasing in every prefix. -/
def OddBallotWord (n : ℕ) :=
  { w : Label n → Row //
    (∀ r, (rowFiber w r).card = n) ∧
    (∀ k, Antitone fun r => prefixCount w r k) ∧ OddRuns w }

noncomputable instance (n : ℕ) : Fintype (OddTableau n) := by
  classical
  unfold OddTableau
  exact Subtype.fintype _

noncomputable instance (n : ℕ) : Fintype (OddBallotWord n) := by
  classical
  unfold OddBallotWord
  exact Subtype.fintype _

/-- Kauers–Zeilberger's odd-run count, with the empty tableau included at zero. -/
noncomputable def H (n : ℕ) : ℕ := Fintype.card (OddTableau n)

end YoungRuns
