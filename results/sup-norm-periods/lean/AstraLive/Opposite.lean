import AstraLive.Diagonal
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

theorem opposite_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (u a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (eq : L (a+b) = L a + L b) :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    ∃ i, i ∈ U (u+a) (-a) ∧ i ∈ U (u+b) (-b) := by
  have step (p q : G) : dist (x p) (x (p + q)) = L q := by
    rw [dist_comm, metric, add_sub_cancel_left]
  have hd : dist (x u) (x (u + a + b)) = L a + L b := by
    rw [add_assoc, step, eq]
  have hba : dist (x (u + b)) (x (u + a + b)) = L a := by
    rw [add_right_comm u a b, step]
  have hpa : 0 < L a := by
    have hp : 0 < dist (x a) (x 0) := dist_pos.mpr (hx.ne ha)
    rwa [metric, sub_zero] at hp
  have hpb : 0 < L b := by
    have hp : 0 < dist (x b) (x 0) := dist_pos.mpr (hx.ne hb)
    rwa [metric, sub_zero] at hp
  have hne : u ≠ u + a + b := by
    intro h
    rw [← h, dist_self] at hd
    linarith only [hd, hpa, hpb]
  have ah : dist (x u) (x (u + a + b)) =
      dist (x u) (x (u + a)) + dist (x (u + a)) (x (u + a + b)) := by
    rw [hd, step, step]
  have ak : dist (x u) (x (u + a + b)) =
      dist (x u) (x (u + b)) + dist (x (u + b)) (x (u + a + b)) := by
    rw [hd, step, hba, add_comm (L b) (L a)]
  obtain ⟨i, s, hs, H⟩ :=
    diagonal_full x hx ht u (u + a) (u + b) (u + a + b) hne ah ak
  have H₁ := H (u + a) (by simp)
  have H₂ := H (u + b) (by simp)
  rw [step, step] at H₁
  rw [step, hba] at H₂
  refine ⟨i, ?_, ?_⟩
  · refine ⟨neg_ne_zero.mpr ha, b, hb, s, hs, ?_, H₁.2⟩
    rw [add_assoc, add_neg_cancel, add_zero, sym]
    exact H₁.1
  · refine ⟨neg_ne_zero.mpr hb, a, ha, s, hs, ?_, ?_⟩
    · rw [add_assoc, add_neg_cancel, add_zero, sym]
      exact H₂.1
    · rw [add_right_comm u b a]
      exact H₂.2

end SupPeriods
