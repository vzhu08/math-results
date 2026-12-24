import AstraLive.Tight
import AstraLive.Independent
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

theorem second_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (P : Set G) [DecidablePred (fun v => v ∈ P)] (hz : (0:G) ∉ P)
    (ind : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) (δ : ℝ) (hd : 0 < δ) (f : G → ℝ)
    (defn : ∀ v, f v = if v ∈ P then L v - δ else L v + δ) (ne : P.Nonempty) (η : ℝ) (he : 5*δ < η)
    (gap : ∀ u v, 0 < L u + L v - L (u-v) → η ≤ L u + L v - L (u-v)) :
    f 0 = δ ∧ (∀ u v, L (u-v) ≤ f u + f v) ∧ (∀ u, ∃ v, L (u-v) = f u + f v) := by
  classical
  let s : G → ℝ := fun u => if u ∈ P then -1 else 1
  obtain ⟨hs, ok, partner⟩ := independent_full L h0 hp symm sub P hz ne ind maximal
  have ht : ∀ u v, L (u-v) ≤ L u + L v := by
    intro u v
    simpa only [sub_eq_add_neg, symm] using sub u (-v)
  have hg : ∀ u v, L (u-v) < L u + L v → η ≤ L u + L v - L (u-v) := by
    intro u v h
    exact gap u v (sub_pos.mpr h)
  have hf : f = fun u => L u + δ * s u := by
    funext u
    rw [defn u]
    by_cases hu : u ∈ P <;> simp [s, hu, sub_eq_add_neg]
  constructor
  · simp [defn, hz, h0]
  · rw [hf]
    exact tight_full L s δ η hd he hs ht hg ok partner

end SupPeriods
