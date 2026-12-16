import Mathlib.SetTheory.Cardinal.Finite

namespace YoungRuns1a

/-- Labels are shifted down by one, from `1, ..., 3*n` to `Fin (3*n)`. -/
@[ext] structure Tableau (n : ℕ) where
  entry : (Fin 3 × Fin n) ≃ Fin (3 * n)
  rows : ∀ r, StrictMono (fun c => entry (r, c))
  columns : ∀ {r s : Fin 3}, r < s → ∀ c, entry (r, c) < entry (s, c)

def Tableau.word {n : ℕ} (T : Tableau n) (i : Fin (3 * n)) : Fin 3 :=
  (T.entry.symm i).1

def rowSet {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter fun i => w i = r

def prefixSet {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) (k : ℕ) : Finset (Fin m) :=
  (rowSet w r).filter fun i => i.val < k

def prefixCount {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) (k : ℕ) : ℕ :=
  (prefixSet w r k).card

/-- A position forms a singleton maximal run iff neither neighbor has the same row. -/
def NoSingleton {m : ℕ} (w : Fin m → Fin 3) : Prop :=
  ∀ i, ∃ j, w j = w i ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)

structure BallotWord (n : ℕ) where
  word : Fin (3 * n) → Fin 3
  balanced : ∀ r, (rowSet word r).card = n
  ballot : ∀ k (r s : Fin 3), r < s → prefixCount word s k ≤ prefixCount word r k

def RestrictedTableau (n : ℕ) := {T : Tableau n // NoSingleton T.word}

def RestrictedBallotWord (n : ℕ) := {W : BallotWord n // NoSingleton W.word}

/-- Kauers–Zeilberger's count, including the empty tableau at `n = 0`. -/
noncomputable def G (n : ℕ) : ℕ := Nat.card (RestrictedTableau n)

abbrev Point := ℤ × ℤ

def Quadrant (p : Point) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

def step (r : Fin 3) : Point :=
  if r = 0 then (1, 0) else if r = 1 then (-1, 1) else (0, -1)

def displacement (r : Fin 3) (k : ℕ) : Point :=
  ((k : ℤ) * (step r).1, (k : ℤ) * (step r).2)

def position {m : ℕ} (w : Fin m → Fin 3) (k : ℕ) : Point :=
  ((prefixCount w 0 k : ℤ) - prefixCount w 1 k,
   (prefixCount w 1 k : ℤ) - prefixCount w 2 k)

/-- A quadrant excursion with the unit step indexed by each letter. The singleton
test is applied to the directions of its steps. -/
structure Excursion (n : ℕ) where
  letters : Fin (3 * n) → Fin 3
  stays : ∀ k, Quadrant (position letters k)
  returns : position letters (3 * n) = (0, 0)
  runs : NoSingleton letters

end YoungRuns1a
