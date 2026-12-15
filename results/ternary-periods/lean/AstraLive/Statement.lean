import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs

namespace Nussbaum

/-- Truth values doubled to 0, 1 and 2. -/
abbrev State (n : ℕ) := Fin n → Fin 3

inductive Formula (n : ℕ)
  | var : Fin n → Formula n
  | const : Fin 3 → Formula n
  | neg : Formula n → Formula n
  | conj : Formula n → Formula n → Formula n
  | disj : Formula n → Formula n → Formula n

def Formula.eval {n : ℕ} (x : State n) : Formula n → Fin 3
  | .var i => x i
  | .const v => v
  | .neg f => ⟨2 - (eval x f).val, by omega⟩
  | .conj f g => min (eval x f) (eval x g)
  | .disj f g => max (eval x f) (eval x g)

def transform {n : ℕ} (f : Fin n → Formula n) (x : State n) : State n :=
  fun i => (f i).eval x

end Nussbaum
