import AstraLive.Adjacent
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

theorem unmixed_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a)  (u a : G) (ha : a ≠ 0) (none : ¬∃ b, b ≠ 0 ∧ L (a-b) = L a + L b) :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    ∀ i, i ∉ U u a ∧ i ∉ U (u+a) (-a) := by
  intro U i
  constructor
  · intro hi
    rcases hi with ⟨_, b, hb, s, hs, one, two⟩
    exact none ⟨b, hb, (adjacent_full x hx ht L metric sym u a b ha hb i s hs one two).1⟩
  · intro hi
    rcases hi with ⟨hna, b, hb, s, hs, one, two⟩
    have h := (adjacent_full x hx ht L metric sym (u+a) (-a) b hna hb i s hs one two).1
    have e : -(a - -b) = -a - b := by
      rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, add_comm]
    apply none
    refine ⟨-b, neg_ne_zero.mpr hb, ?_⟩
    rw [← sym (a - -b), e, h, sym a, sym b]

end SupPeriods
