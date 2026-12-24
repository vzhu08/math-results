import AstraLive.Cover
import AstraLive.Retained
import AstraLive.Threshold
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

theorem both_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (A B : Set G) (U : G → G → Set (Fin n))
    (ha : A.Nonempty) (hb : B.Nonempty)
    (na : ∀ a, a ∈ A ↔ -a ∈ A) (nb : ∀ a, a ∈ B ↔ -a ∈ B)
    (dis : ∀ g a i, i ∈ U g a → i ∉ U (g+a) (-a))
    (diag : ∀ g a b, a ∈ A → b ∈ B → ∃ i, i ∈ U (g+a) (-a) ∧ i ∈ U (g+b) (-b))
    (meet : ∀ g a b, a ∈ A → b ∈ B → ∃ i, i ∈ U g a ∧ i ∈ U g b)  :
    ∃ H : G → Fin n → Bool,
      (∀ g a, a ∈ A → (∃ i ∈ U g a, H g i = true) ∨ (∃ i ∈ U (g+a) (-a), H (g+a) i = true)) ∧
      (∀ g b, b ∈ B → (∃ i ∈ U g b, H g i = false) ∨ (∃ i ∈ U (g+b) (-b), H (g+b) i = false)) := by
  obtain ⟨p, pa, pb, _⟩ := threshold_full A B ha hb U meet
  obtain ⟨c, hl, hr⟩ := retained_full A B U p na nb dis diag pa pb
  exact cover_full A B U p na nb pa pb c hl hr

end SupPeriods
