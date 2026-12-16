import AstraLive.OddRunParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! First-run splitting follows the graded walk construction for 1a.
 In the odd case a switch costs one letter and a same-direction
extension costs two. All products preserve word order. -/

namespace YoungRuns
noncomputable section
open scoped Classical

variable {R : Type*} [Ring R] (S : Row → R)

def oddWeight (l : List Row) : R :=
  if OddLegal l then (l.map S).prod else 0

def oddPaths (m : ℕ) : R :=
  ∑ w : Fin m → Row, oddWeight S (List.ofFn w)

def oddStarts (i : Row) (m : ℕ) : R :=
  ∑ w : Fin m → Row, if (List.ofFn w).head? = some i then oddWeight S (List.ofFn w) else 0

private theorem split_first (m : ℕ) (f : List Row → R) :
    (∑ w : Fin (m+1) → Row, f (List.ofFn w)) =
      ∑ i : Row, ∑ w : Fin m → Row, f (i :: List.ofFn w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Row)).sum_comp
    (fun w => f (List.ofFn w)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, List.ofFn_cons]

@[simp] theorem oddPaths_zero : oddPaths S 0 = 1 := by simp [oddPaths, oddWeight]
@[simp] theorem oddStarts_zero (i : Row) : oddStarts S i 0 = 0 := by simp [oddStarts]

theorem oddStarts_succ (i : Row) (m : ℕ) :
    oddStarts S i (m+1) = ∑ w : Fin m → Row, oddWeight S (i :: List.ofFn w) := by
  unfold oddStarts
  rw [split_first m (fun l => if l.head? = some i then oddWeight S l else 0)]
  simp only [List.head?_cons, Option.some.injEq, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Fintype.sum_ite_eq' _ _

@[simp] theorem oddStarts_one (i : Row) : oddStarts S i 1 = S i := by
  rw [oddStarts_succ]
  have h := oddLegal_switch i [] (by simp)
  simp [oddWeight, h]

theorem oddPaths_succ (m : ℕ) : oddPaths S (m+1) = ∑ i, oddStarts S i (m+1) := by
  simp only [oddStarts_succ, oddPaths, split_first]

theorem oddStarts_step (i : Row) (m : ℕ) :
    oddStarts S i (m+2) =
      S i * (oddPaths S (m+1) - oddStarts S i (m+1)) +
      S i * S i * oddStarts S i m := by
  rw [oddStarts_succ, split_first m (fun l => oddWeight S (i :: l)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), oddPaths_succ,
    ← Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hji := (Finset.mem_erase.mp hj).1
    rw [oddStarts_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have he := oddLegal_switch i (j :: List.ofFn w) (by simp [hji])
    simp [oddWeight, he, mul_ite]
  · unfold oddStarts
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases he : (List.ofFn w).head? = some i <;>
      simp [oddWeight, oddLegal_pair, he, mul_ite, mul_assoc]

end
end YoungRuns
