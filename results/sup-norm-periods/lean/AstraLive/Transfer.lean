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

theorem transfer_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x z : G → Fin n → ℝ)
    (incl : ∀ a b, a ≠ b → ∀ i, x a i - x b i = dist (x a) (x b) → z a i - z b i = dist (z a) (z b))
    (s : G → Fin n → Bool)
    (works : ∀ a b, a ≠ b → ∃ i, (x a i - x b i = dist (x a) (x b) ∧ s a i = true ∧ s b i = false) ∨
      (x b i - x a i = dist (x a) (x b) ∧ s b i = true ∧ s a i = false)) :
    ∀ a b, a ≠ b → ∃ i, (z a i - z b i = dist (z a) (z b) ∧ s a i = true ∧ s b i = false) ∨
      (z b i - z a i = dist (z a) (z b) ∧ s b i = true ∧ s a i = false) := by
  intro a b hab
  obtain ⟨i, h | h⟩ := works a b hab
  · exact ⟨i, Or.inl ⟨incl a b hab i h.1, h.2⟩⟩
  · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
    rw [dist_comm]
    apply incl b a hab.symm i
    rw [dist_comm]
    exact h.1

end SupPeriods
