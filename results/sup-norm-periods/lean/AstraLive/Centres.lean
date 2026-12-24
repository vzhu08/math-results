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

theorem centres_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (t : G) (ht : t ≠ 0)
    (terminal : ∀ r, r ≠ 0 → L (t+r) < L t + L r) :
    ∀ v, |L (v+t) - L v| = L t ↔ v = 0 ∨ v = -t := by
  intro v
  constructor
  · intro he
    rcases le_total 0 (L (v+t) - L v) with h | h
    · rw [abs_of_nonneg h] at he
      by_cases hv : v = 0
      · exact Or.inl hv
      · have hh := terminal v hv
        rw [add_comm t v] at hh
        exfalso
        linarith
    · rw [abs_of_nonpos h] at he
      by_cases hv : v = -t
      · exact Or.inr hv
      · have hn : -(v+t) ≠ 0 := by
          intro hz
          apply hv
          have hz' : v + t = 0 := neg_eq_zero.mp hz
          calc
            v = v + t + -t := by simp [add_assoc]
            _ = -t := by rw [hz', zero_add]
        have hh := terminal (-(v+t)) hn
        have heq : t + -(v+t) = -v := by
          rw [neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
        rw [heq, symm v, symm (v+t)] at hh
        exfalso
        linarith
  · rintro (rfl | rfl)
    · rw [zero_add, h0, sub_zero, abs_of_pos (hp t ht)]
    · rw [neg_add_cancel, h0, symm t, zero_sub, abs_neg, abs_of_pos (hp t ht)]

end SupPeriods
