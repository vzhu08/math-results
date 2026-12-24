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

theorem chooseedge_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (A B : G → G → Prop)
    (sa : ∀ g h, A g h → A h g) (sb : ∀ g h, B g h → B h g)
    (p : G → Fin n)
    (na : ∀ g h, A g h → p g ≠ p h) (nb : ∀ g h, B g h → p g ≠ p h)
    (order : ∀ g h k, A g h → B g k → p h ≤ p k) :
    ∃ c : G → Bool, (∀ g h, A g h → c g = true ∨ c h = true) ∧
      (∀ g h, B g h → c g = false ∨ c h = false) := by
  classical
  let P : G → Prop := fun g => ∃ h, A g h ∧ p g < p h
  refine ⟨fun g => if P g then true else false, ?_, ?_⟩
  · intro g h hag
    rcases lt_or_gt_of_ne (na g h hag) with hlt | hgt
    · left
      exact if_pos (show P g from ⟨h, hag, hlt⟩)
    · right
      exact if_pos (show P h from ⟨g, sa g h hag, hgt⟩)
  · have hn : ∀ g h, B g h → p h < p g → ¬ P g := by
      intro g h hbg hlt
      rintro ⟨k, hak, hpk⟩
      exact (not_lt_of_ge (order g k h hak hbg)) (lt_trans hlt hpk)
    intro g h hbg
    rcases lt_or_gt_of_ne (nb g h hbg) with hlt | hgt
    · right
      exact if_neg (hn h g (sb g h hbg) hlt)
    · left
      exact if_neg (hn g h hbg hgt)

end SupPeriods
