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

theorem reduction_full {n : ℕ}
    (bound : ∀ (p : ℕ) [NeZero p] (z : ZMod p → Fin n → ℝ), Function.Injective z →
      (∀ g h t : ZMod p, dist (z (g+t)) (z (h+t)) = dist (z g) (z h)) → p ≤ 2^n)
    (D : Set (Fin n → ℝ)) (T : D → D)
    (hne : ∀ x y : D, dist (T x) (T y) ≤ dist x y) (x : D) :
    Function.minimalPeriod T x ≤ 2 ^ n := by
  let p := Function.minimalPeriod T x
  change p ≤ 2 ^ n
  by_cases hp : p = 0
  · exact hp ▸ Nat.zero_le _
  letI : NeZero p := ⟨hp⟩
  let y : ZMod p → D := fun t => T^[t.val] x
  have hy : Function.Injective y := by
    intro a b hab
    apply ZMod.val_injective p
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := T) (x := x) a.val_lt b.val_lt).mp hab
  have hstep (t : ZMod p) : y (t + 1) = T (y t) := by
    have ht : t + 1 = ((t.val + 1 : ℕ) : ZMod p) := by simp
    rw [ht]
    change T^[(((t.val + 1 : ℕ) : ZMod p)).val] x = T (T^[t.val] x)
    rw [ZMod.val_natCast]
    change T^[(t.val + 1) % Function.minimalPeriod T x] x = _
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  have hnat (g h : ZMod p) (k : ℕ) :
      dist (y (g + (k : ZMod p))) (y (h + (k : ZMod p))) ≤
        dist (y g) (y h) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, ← add_assoc, hstep, hstep]
      exact (hne _ _).trans ih
  have hle (g h t : ZMod p) :
      dist (y (g + t)) (y (h + t)) ≤ dist (y g) (y h) := by
    simpa using hnat g h t.val
  let z : ZMod p → Fin n → ℝ := fun t => (y t).val
  apply bound p z
  · intro a b hab
    exact hy (Subtype.ext hab)
  · intro g h t
    change dist (y (g + t)) (y (h + t)) = dist (y g) (y h)
    apply le_antisymm (hle g h t)
    simpa using hle (g + t) (h + t) (-t)

end SupPeriods
