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

theorem extend_full {G : Type} [AddCommGroup G] [Fintype G] (L M : G → ℝ)
    (hs : ∀ d e, L (d+e) ≤ L d + L e)
    (hp : ∀ d e, L (d+e) = L d + L e → M (d+e) = M d + M e)
    (a b c : G) (h : L (a+b+c) = L a + L b + L c) :
    L (a+b) = L a + L b ∧ L (a+c) = L a + L c ∧ L (b+c) = L b + L c ∧
      M (a+b+c) = M a + M b + M c := by
  have hab : L (a+b) = L a + L b := by
    linarith [hs a b, hs (a+b) c]
  have hac : L (a+c) = L a + L c := by
    have h' := hs (a+c) b
    rw [add_assoc a c b, add_comm c b, ← add_assoc a b c] at h'
    linarith [hs a c]
  have hbc : L (b+c) = L b + L c := by
    have h' := hs a (b+c)
    rw [← add_assoc a b c] at h'
    linarith [hs b c]
  have habc : L (a+b+c) = L (a+b) + L c := by
    rw [hab, h]
  refine ⟨hab, hac, hbc, ?_⟩
  rw [hp (a+b) c habc, hp a b hab]

end SupPeriods
