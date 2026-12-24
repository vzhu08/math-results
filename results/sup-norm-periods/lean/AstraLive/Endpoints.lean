import AstraLive.Isolated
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

theorem endpoints_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c)
    (P : Set G) (hz : (0:G) ∉ P)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) :
    ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → a-b ∈ P := by
  intro a b ha hb hab
  obtain ⟨hne, hterminal⟩ := isolated_full L h0 hp symm sub short a b ha hb hab
  by_contra hout
  obtain ⟨v, hv, heq⟩ := maximal (a - b) hne hout
  have hvne : v ≠ 0 := by
    intro h
    exact hz (h ▸ hv)
  have hs := hterminal (-v) (neg_ne_zero.mpr hvne)
  rw [← sub_eq_add_neg, symm v, heq] at hs
  exact (lt_irrefl _ hs)

end SupPeriods
