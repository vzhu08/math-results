import AstraLive.YoungRuns1a.Definitions
import Mathlib.Data.List.SplitBy

namespace YoungRuns1a

/-- Maximal constant-direction blocks of a word, in order. -/
def maximalRuns (l : List (Fin 3)) : List (List (Fin 3)) :=
  l.splitBy (· == ·)

def listLetters {m : ℕ} (l : List (Fin 3)) (hl : l.length = m) (i : Fin m) : Fin 3 :=
  l[i.val]'(hl.symm ▸ i.isLt)

/-- A walk encoded by its ordered maximal constant-direction blocks. -/
@[ext] structure RunExcursion (n : ℕ) where
  blocks : List (List (Fin 3))
  length_eq : blocks.flatten.length = 3 * n
  maximal : maximalRuns blocks.flatten = blocks
  long : ∀ b ∈ blocks, 2 ≤ b.length
  stays : ∀ k, Quadrant (position (listLetters blocks.flatten length_eq) k)
  returns : position (listLetters blocks.flatten length_eq) (3 * n) = (0, 0)

end YoungRuns1a
