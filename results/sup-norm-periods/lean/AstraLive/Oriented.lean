import AstraLive.Flipstable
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

theorem oriented_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) (i : Fin n) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ z : G → Fin n → ℝ, Function.Injective z ∧ (∀ a, z a i = s*x a i) ∧
      (∀ a b, dist (z a) (z b) = dist (x a) (x b)) ∧
      ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (z a) < ρ) → ∀ a b, a ≠ b → ∀ j,
      z a j - z b j = dist (z a) (z b) → y a j - y b j = dist (y a) (y b) := by
  rcases hs with rfl | rfl
  · exact ⟨x, hx, fun a => (one_mul (x a i)).symm, fun _ _ => rfl, stable⟩
  · let R := fun z : Fin n → ℝ => fun j => if j = i then -z j else z j
    have hinv : Function.Involutive R := (reflect_full i).1
    have hd : ∀ u v, dist (R u) (R v) = dist u v := (reflect_full i).2
    refine ⟨fun a => R (x a), hinv.injective.comp hx, ?_, ?_, ?_⟩
    · intro a
      simp [R]
    · exact fun a b => hd (x a) (x b)
    · intro y hyt hy a b hab j hj
      exact flipstable_full x hx ht ρ hr stable i y hyt hy a b hab j
        (hj.trans (hd (x a) (x b)))

end SupPeriods
