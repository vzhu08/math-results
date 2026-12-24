import AstraLive.Endpoints
import AstraLive.Lower
import AstraLive.Sides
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

theorem bipart_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (P : Set G) [DecidablePred (fun v => v ∈ P)] (hz : (0:G) ∉ P)
    (ind : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) (δ : ℝ) (hd : 0 < δ) (f : G → ℝ)
    (defn : ∀ v, f v = if v ∈ P then L v - δ else L v + δ) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c)
    (keepdrop : let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
      (∀ a b, L (a+b) = L a + L b → M (a+b) = M a + M b) ∧
      ∀ d ∈ P, M d = L d - 2*δ) :
    (∀ a, a ∈ P ↔ -a ∈ P) ∧
    ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P) := by
  let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
  refine sides_full L h0 hp symm sub M P δ hd (lower_full f).2
    keepdrop.1 keepdrop.2 ?_ hz ind
    (endpoints_full L h0 hp symm sub short P hz maximal)
  intro d _ hdout
  have h : f (0 + d) - f 0 ≤ M d := (lower_full f).1 d 0
  rw [zero_add, defn d, if_neg hdout, defn 0, if_neg hz, h0, zero_add,
    add_sub_cancel_right] at h
  exact h

end SupPeriods
