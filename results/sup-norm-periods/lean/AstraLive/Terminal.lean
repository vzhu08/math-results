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

theorem terminal_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (hs : ∀ d e, L (d+e) ≤ L d + L e) (d : G) (hd : d ≠ 0) :
    ∃ r, d+r ≠ 0 ∧ L (d+r) = L d + L r ∧
      ∀ e, e ≠ 0 → L (d+r+e) < L (d+r) + L e := by
  classical
  let S := Finset.univ.filter fun r : G => L (d + r) = L d + L r
  have hS : S.Nonempty := by
    refine ⟨0, ?_⟩
    simp [S, h0]
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image S (fun r => L (d + r)) hS
  have hr' : L (d + r) = L d + L r := (Finset.mem_filter.mp hr).2
  have hnr : 0 ≤ L r := by
    by_cases h : r = 0
    · rw [h, h0]
    · exact (hp r h).le
  refine ⟨r, ?_, hr', ?_⟩
  · intro h
    rw [h, h0] at hr'
    linarith [hp d hd]
  · intro e he
    by_contra h
    have heq : L (d + r + e) = L (d + r) + L e :=
      le_antisymm (hs (d + r) e) (le_of_not_gt h)
    have hmem : r + e ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [add_assoc] at heq
      linarith [hs d (r + e), hs r e]
    have hm : L (d + (r + e)) ≤ L (d + r) := hmax (r + e) hmem
    rw [← add_assoc] at hm
    linarith [hp e he]

end SupPeriods
