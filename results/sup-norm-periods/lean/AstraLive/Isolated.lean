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

theorem isolated_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c)
    (d e : G) (hd : d ≠ 0) (he : e ≠ 0) (h : L (d-e) = L d + L e) :
    d-e ≠ 0 ∧ ∀ r, r ≠ 0 → L (d-e+r) < L (d-e) + L r := by
  constructor
  · intro hz
    rw [hz, h0] at h
    linarith [hp d hd, hp e he]
  · intro r hr
    have hs := short d (-e) r hd (neg_ne_zero.mpr he) hr
    rw [symm e, ← sub_eq_add_neg, ← h] at hs
    exact hs

end SupPeriods
