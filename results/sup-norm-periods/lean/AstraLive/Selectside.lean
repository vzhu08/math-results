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

theorem selectside_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (P : Set G) (C : G → Set G) (U : G → G → Set (Fin n))
    (neg : ∀ a, a ∈ P ↔ -a ∈ P) (cn : ∀ a, C (-a) = C a)
    (localwin : ∀ D : Set G, D ≠ ∅ → (∃ a, C a = D ∧ a ∈ P) → (∃ b, C b = D ∧ b ∉ P) →
      ∃ H : G → Fin n → Bool, ∀ g a, C a = D →
        (∃ i ∈ U g a, (H g i = true ↔ a ∈ P)) ∨
        (∃ i ∈ U (g+a) (-a), (H (g+a) i = true ↔ -a ∈ P))) :
    ∃ H : Set G → G → Fin n → Bool, ∀ g a b, C a ≠ ∅ → C a = C b → (a ∈ P ↔ b ∉ P) →
      (∃ i ∈ U g a, (H (C a) g i = true ↔ a ∈ P)) ∨
      (∃ i ∈ U (g+a) (-a), (H (C (-a)) (g+a) i = true ↔ -a ∈ P)) := by
  classical
  have hs : ∀ D : Set G, ∃ H : G → Fin n → Bool,
      (D ≠ ∅ ∧ (∃ a, C a = D ∧ a ∈ P) ∧ (∃ b, C b = D ∧ b ∉ P)) →
      ∀ g a, C a = D →
        (∃ i ∈ U g a, (H g i = true ↔ a ∈ P)) ∨
        (∃ i ∈ U (g+a) (-a), (H (g+a) i = true ↔ -a ∈ P)) := by
    intro D
    by_cases h : D ≠ ∅ ∧ (∃ a, C a = D ∧ a ∈ P) ∧ (∃ b, C b = D ∧ b ∉ P)
    · obtain ⟨H, hH⟩ := localwin D h.1 h.2.1 h.2.2
      exact ⟨H, fun _ => hH⟩
    · exact ⟨fun _ _ => false, fun hd => (h hd).elim⟩
  refine ⟨fun D => Classical.choose (hs D), ?_⟩
  intro g a b hne hab hopp
  have hm : C a ≠ ∅ ∧ (∃ x, C x = C a ∧ x ∈ P) ∧ (∃ y, C y = C a ∧ y ∉ P) := by
    by_cases ha : a ∈ P
    · exact ⟨hne, ⟨a, rfl, ha⟩, ⟨b, hab.symm, hopp.mp ha⟩⟩
    · have hb : b ∈ P := by
        by_contra h
        exact ha (hopp.mpr h)
      exact ⟨hne, ⟨b, hab.symm, hb⟩, ⟨a, rfl, ha⟩⟩
  rw [cn a]
  exact Classical.choose_spec (hs (C a)) hm g a rfl

end SupPeriods
