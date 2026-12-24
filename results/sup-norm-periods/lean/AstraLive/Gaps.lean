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

theorem gaps_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ) (L : G → ℝ) :
    ∃ η : ℝ, 0 < η ∧
      (∀ d, 0 < L d → η ≤ L d) ∧
      (∀ g d i, 0 < L d - (x (g+d) i - x g i) → η ≤ L d - (x (g+d) i - x g i)) ∧
      (∀ u v, 0 < L u + L v - L (u-v) → η ≤ L u + L v - L (u-v)) ∧
      (∀ d v, 0 < L d - |L (v+d) - L v| → η ≤ L d - |L (v+d) - L v|) := by
  classical
  have hfin : ∀ (α : Type) [Fintype α] (f : α → ℝ),
      ∃ a : ℝ, 0 < a ∧ ∀ i, 0 < f i → a ≤ f i := by
    intro α _ f
    let s : Finset ℝ := insert 1 ((Finset.univ.image f).filter (fun r => 0 < r))
    have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    refine ⟨s.min' hs, ?_, ?_⟩
    · have hm := s.min'_mem hs
      rcases Finset.mem_insert.mp hm with h | h
      · rw [h]
        exact zero_lt_one
      · exact (Finset.mem_filter.mp h).2
    · intro i hi
      apply s.min'_le
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩))
  obtain ⟨a, ha, ha'⟩ := hfin G L
  obtain ⟨b, hb, hb'⟩ := hfin (G × G × Fin n)
    (fun p => L p.2.1 - (x (p.1 + p.2.1) p.2.2 - x p.1 p.2.2))
  obtain ⟨c, hc, hc'⟩ := hfin (G × G)
    (fun p => L p.1 + L p.2 - L (p.1 - p.2))
  obtain ⟨e, he, he'⟩ := hfin (G × G)
    (fun p => L p.1 - |L (p.2 + p.1) - L p.2|)
  refine ⟨min (min a b) (min c e), lt_min (lt_min ha hb) (lt_min hc he),
    ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (ha' d hd))
  · intro g d i hi
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hb' (g, d, i) hi))
  · intro u v huv
    exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (hc' (u, v) huv))
  · intro d v hdv
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (he' (d, v) hdv))

end SupPeriods
