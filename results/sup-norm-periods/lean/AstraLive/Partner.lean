import AstraLive.Terminal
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

theorem partner_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (P : Set G) [DecidablePred (fun v => v ∈ P)] (hz : (0:G) ∉ P)
    (ind : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) (d : G) (hn : d ≠ 0) :
    ∃ r, L (d+r) = L d + L r ∧ -(d+r) ∈ P := by
  obtain ⟨r, hnr, hr, ht⟩ := terminal_full L h0 hp sub d hn
  refine ⟨r, hr, ?_⟩
  by_contra h
  obtain ⟨b, hb, heq⟩ := maximal (-(d + r)) (neg_ne_zero.mpr hnr) h
  have hbn : b ≠ 0 := by
    intro hzero
    exact hz (hzero ▸ hb)
  have he : -(d + r) - b = -(d + r + b) := by
    simp only [sub_eq_add_neg, neg_add]
  rw [he, symm, symm] at heq
  exact (ht b hbn).ne heq

end SupPeriods
