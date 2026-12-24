import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SupPeriods

theorem install_full {n : ℕ} {X : Type} (x : X → Fin n → ℝ) (op : X → X → X) (e : X) (inv : X → X)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (left : ∀ a, op e a = a)
    (right : ∀ a, op a e = a) (inverse : ∀ a, op (inv a) a = e) (comm : ∀ a b, op a b = op b a)
    (iso : ∀ a b c, dist (x (op a c)) (x (op b c)) = dist (x a) (x b)) :
    ∃ inst : AddCommGroup X, ∀ a b c : X, dist (x (a+c)) (x (b+c)) = dist (x a) (x b) := by
  letI : Add X := ⟨op⟩
  letI : Zero X := ⟨e⟩
  letI : Neg X := ⟨inv⟩
  letI G : AddCommGroup X :=
    { add := op
      zero := e
      neg := inv
      add_assoc := assoc
      zero_add := left
      add_zero := right
      neg_add_cancel := inverse
      add_comm := comm
      nsmul := nsmulRec
      zsmul := zsmulRec }
  exact ⟨G, iso⟩

end SupPeriods
