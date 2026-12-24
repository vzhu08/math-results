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

theorem regular_full {n : ℕ} {X : Type} (x : X → Fin n → ℝ) (hx : Function.Injective x) {G : Type} [AddCommGroup G]
    (T : G → X → X) (zero : ∀ u, T 0 u = u)
    (act : ∀ g h u, T (g+h) u = T g (T h u))
    (trans : ∀ u v, ∃ g, T g u = v)
    (iso : ∀ g u v, dist (x (T g u)) (x (T g v)) = dist (x u) (x v)) [Nonempty X] :
    ∃ op : X → X → X, ∃ e : X, ∃ inv : X → X,
      (∀ a b c, op (op a b) c = op a (op b c)) ∧ (∀ a, op e a = a) ∧
      (∀ a, op a e = a) ∧ (∀ a, op (inv a) a = e) ∧ (∀ a b, op a b = op b a) ∧
      ∀ a b c, dist (x (op a c)) (x (op b c)) = dist (x a) (x b) := by
  let e : X := Classical.choice (inferInstance : Nonempty X)
  let r : X → G := fun a => Classical.choose (trans e a)
  have hr (a : X) : T (r a) e = a := Classical.choose_spec (trans e a)
  have comm (g h : G) (u : X) : T g (T h u) = T h (T g u) := by
    rw [← act, add_comm g h, act]
  have agree (g h : G) (he : T g e = T h e) (u : X) : T g u = T h u := by
    obtain ⟨k, hk⟩ := trans e u
    rw [← hk, comm g k e, comm h k e, he]
  have mul (a b : X) : T (r a) b = T (r b) a := by
    calc
      T (r a) b = T (r a) (T (r b) e) := congrArg (T (r a)) (hr b).symm
      _ = T (r b) (T (r a) e) := comm (r a) (r b) e
      _ = T (r b) a := congrArg (T (r b)) (hr a)
  refine ⟨fun a b => T (r a) b, e, fun a => T (-r a) e, ?_, ?_, hr, ?_, mul, ?_⟩
  · intro a b c
    change T (r (T (r a) b)) c = T (r a) (T (r b) c)
    rw [← act (r a) (r b) c]
    apply agree
    rw [hr, act, hr]
  · intro a
    exact (mul e a).trans (hr a)
  · intro a
    change T (r (T (-r a) e)) a = e
    rw [mul (T (-r a) e) a, ← act, add_neg_cancel, zero]
  · intro a b c
    change dist (x (T (r a) c)) (x (T (r b) c)) = dist (x a) (x b)
    rw [mul a c, mul b c, iso]

end SupPeriods
