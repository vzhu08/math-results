import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CatalystHeight

/-- Absolute coordinates of an ordered integral frame. -/
structure Site where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  hp : 1 ≤ p
  hq : 0 ≤ q
  hr : 0 ≤ r
  hs : 0 ≤ s
  ord : q ≤ p
  tie : q = p → p = 1 ∧ r + 1 ≤ s

end CatalystHeight
