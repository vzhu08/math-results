import AstraLive.Meet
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

theorem intersection_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (u a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (eq : L (a-b) = L a + L b) :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    ∃ i, i ∈ U u a ∧ i ∈ U u b := by
  have h₁ : dist (x (u+a)) (x u) = L a := by
    rw [metric, add_sub_cancel_left]
  have h₂ : dist (x u) (x (u+b)) = L b := by
    rw [dist_comm, metric, add_sub_cancel_left]
  have hadd : dist (x (u+a)) (x (u+b)) =
      dist (x (u+a)) (x u) + dist (x u) (x (u+b)) := by
    rw [h₁, h₂, metric, add_sub_add_left_eq_sub, eq]
  have hp : 0 < dist (x (u+a)) (x (u+b)) := by
    rw [hadd]
    exact add_pos_of_pos_of_nonneg
      (dist_pos.mpr (hx.ne (by simpa using ha))) dist_nonneg
  have hne : u+a ≠ u+b := by
    intro h
    exact (dist_pos.mp hp) (congrArg x h)
  obtain ⟨i, s, hs, hsa, hsb⟩ := meet_full x hx ht u (u+a) (u+b) hne hadd
  rw [h₁] at hsa
  rw [h₂] at hsb
  refine ⟨i, ⟨ha, b, hb, s, hs, hsa, hsb⟩, ⟨hb, a, ha, -s, ?_, ?_, ?_⟩⟩
  · rcases hs with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg])
  · linarith only [hsb]
  · linarith only [hsa]

end SupPeriods
