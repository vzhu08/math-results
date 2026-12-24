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

theorem sides_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (M : G → ℝ) (P : Set G) (δ : ℝ) (hd : 0 < δ)
    (sym : ∀ d, M (-d) = M d)
    (keep : ∀ a b, L (a+b) = L a + L b → M (a+b) = M a + M b)
    (drop : ∀ a ∈ P, M a = L a - 2*δ)
    (out : ∀ a, a ≠ 0 → a ∉ P → L a ≤ M a)
    (zero : (0:G) ∉ P)
    (indep : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (ends : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → a-b ∈ P) :
    (∀ a, a ∈ P ↔ -a ∈ P) ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P) := by
  constructor
  · have neg_mem : ∀ a : G, a ∈ P → -a ∈ P := by
      intro a ha
      have ha0 : a ≠ 0 := by
        intro h
        exact zero (h ▸ ha)
      by_contra hn
      have h := out (-a) (neg_ne_zero.mpr ha0) hn
      rw [symm a, sym a, drop a ha] at h
      linarith
    intro a
    constructor
    · exact neg_mem a
    · intro h
      simpa only [neg_neg] using neg_mem (-a) h
  · intro a b ha hb hab
    constructor
    · intro hpa hpb
      exact (ne_of_lt (indep a hpa b hpb)) hab
    · intro hpb
      by_contra hpa
      have hk := keep a (-b) (by
        simpa only [sub_eq_add_neg, symm] using hab)
      rw [← sub_eq_add_neg, sym b, drop (a-b) (ends a b ha hb hab)] at hk
      linarith [out a ha hpa, out b hb hpb]

end SupPeriods
