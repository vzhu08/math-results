import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

open Finset

namespace Agreement

variable {V : Type*} [Fintype V] [DecidableEq V]

def A (f g : V → V) : Finset V :=
  univ.filter fun i => f i = g i

abbrev dup (f g : V → V) (i j : V) : Prop :=
  (f i = g i ∧ f j = g j) ∨ (f i = g j ∧ f j = g i)

end Agreement
