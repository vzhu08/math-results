import AstraLive.Honour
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

theorem consistent_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (P : Set G) (C : G → Set G)
    (R : G → Fin n → G → Bool → Prop) (U : G → G → Set (Fin n))
    (opp : ∀ u i a b, R u i a true → R u i b false →
      i ∈ U u a ∧ i ∈ U u b ∧ C a = C b ∧ (a ∈ P ↔ b ∉ P))
    (H : Set G → G → Fin n → Bool) :
    ∃ s : G → Fin n → Bool, ∀ u i a t, R u i a t →
      (i ∈ U u a → (H (C a) u i = true ↔ a ∈ P)) → s u i = t := by
  have hc : ∀ u i a b,
      (i ∈ U u a → (H (C a) u i = true ↔ a ∈ P)) →
      (i ∈ U u b → (H (C b) u i = true ↔ b ∈ P)) →
      R u i a true → R u i b false → False := by
    intro u i a b ha hb ra rb
    obtain ⟨hia, hib, heq, hp⟩ := opp u i a b ra rb
    have h₁ := ha hia
    have h₂ := hb hib
    rw [heq] at h₁
    have hab : a ∈ P ↔ b ∈ P := h₁.symm.trans h₂
    by_cases h : b ∈ P
    · exact (hp.mp (hab.mpr h)) h
    · exact h (hab.mp (hp.mpr h))
  obtain ⟨s, hs⟩ := honour_full R
    (fun u i a => i ∈ U u a → (H (C a) u i = true ↔ a ∈ P)) hc
  exact ⟨s, fun u i a t hr ha => hs u i a t ha hr⟩

end SupPeriods
