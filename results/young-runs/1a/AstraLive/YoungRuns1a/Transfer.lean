import Mathlib.Algebra.BigOperators.Ring.Finset

namespace YoungRuns1a

open scoped BigOperators

/-- Eliminate the first-run contributions. `A i` counts contributions starting
in direction `i`, `F i` is the allowed run series in that direction, and
`E i` is a left inverse of `1 - T i + T i * T i`. This works in a
noncommutative operator algebra. -/
theorem eliminate_run_weights {ι R : Type*} [Fintype ι] [Ring R]
    (A F T E : ι → R) (U : R)
    (hU : U = 1 + ∑ i, A i)
    (hA : ∀ i, A i = F i * (U - A i))
    (hF : ∀ i, (1 - T i) * F i = T i * T i)
    (hE : ∀ i, E i * (1 - T i + T i * T i) = 1) :
    (1 - ∑ i, E i * (T i * T i)) * U = 1 := by
  have hreduced (i : ι) : A i = (E i * (T i * T i)) * U := by
    have hprod : (1 - T i) * A i = (T i * T i) * (U - A i) := calc
      _ = (1 - T i) * (F i * (U - A i)) := congrArg ((1 - T i) * ·) (hA i)
      _ = _ := by rw [← mul_assoc, hF]
    have hcancel : (1 - T i + T i * T i) * A i = (T i * T i) * U := by
      rw [add_mul, hprod, mul_sub, sub_add_cancel]
    calc
      A i = E i * ((1 - T i + T i * T i) * A i) := by rw [← mul_assoc, hE, one_mul]
      _ = _ := by rw [hcancel, ← mul_assoc]
  rw [sub_mul, one_mul, Finset.sum_mul]
  have hsum : (∑ i, (E i * (T i * T i)) * U) = ∑ i, A i :=
    Finset.sum_congr rfl (fun i _ => (hreduced i).symm)
  rw [hsum]
  exact sub_eq_iff_eq_add.mpr hU

end YoungRuns1a
