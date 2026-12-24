import AstraLive.Ends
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

theorem exclusive_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c) :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    ∀ u a i, i ∈ U u a → i ∉ U (u+a) (-a) := by
  dsimp only
  intro u a i h₁ h₂
  rcases h₁ with ⟨ha, b, hb, s, hs, hsa, hsb⟩
  rcases h₂ with ⟨_, c, hc, t, ht', hta, htc⟩
  rw [add_assoc u a (-a), add_neg_cancel, add_zero, sym a] at hta
  have hd (p q : G) : dist (x (p + q)) (x p) = L q := by
    rw [metric, add_comm p q, add_sub_cancel_right]
  have hne (p q : G) (hq : q ≠ 0) : p + q ≠ p := by
    intro h
    exact hq (add_left_cancel (h.trans (add_zero p).symm))
  have hpos : 0 < L a := by
    rw [← hd u a]
    exact dist_pos.mpr (hx.ne (hne u a ha))
  rcases hs with rfl | rfl <;> rcases ht' with rfl | rfl
  · linarith only [hpos, hsa, hta]
  · apply ends_full x hx ht L metric short (u + b) u (u + a) (u + a + c)
      (hne u b hb) (hne u a ha).symm (hne (u + a) c hc).symm i
    · rw [dist_comm, hd]
      linarith only [hsb]
    · rw [hd]
      linarith only [hsa]
    · rw [hd]
      linarith only [htc]
  · apply ends_full x hx ht L metric short (u + a + c) (u + a) u (u + b)
      (hne (u + a) c hc) (hne u a ha) (hne u b hb).symm i
    · rw [dist_comm, hd]
      linarith only [htc]
    · rw [dist_comm, hd]
      linarith only [hsa]
    · rw [hd]
      linarith only [hsb]
  · linarith only [hpos, hsa, hta]

end SupPeriods
