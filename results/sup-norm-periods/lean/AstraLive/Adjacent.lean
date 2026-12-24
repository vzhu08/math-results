import AstraLive.Oppose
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

theorem adjacent_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (u a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin n) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (one : s*x (u+a) i - s*x u i = L a) (two : s*x u i - s*x (u+b) i = L b) :
    L (a-b) = L a + L b ∧ L (b-a) = L b + L a := by
  have hsym : L (b-a) = L (a-b) := by
    rw [← neg_sub a b, sym]
  rcases hs with rfl | rfl
  · simp only [one_mul] at one two
    have h := oppose_full x hx ht L metric a b u i one two
    exact ⟨h, by rw [hsym, h, add_comm]⟩
  · have h := oppose_full x hx ht L metric b a u i (by linarith [two]) (by linarith [one])
    exact ⟨by rw [← hsym, h, add_comm], h⟩

end SupPeriods
