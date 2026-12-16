import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace FreudArrays

def err (a b c n k : ℝ) : ℝ := b*(a+b+c+k)-n

theorem step (a b c d e n k h : ℝ) :
    let u := b*(a-c)
    let v := c*(b-d)
    let w := d*(c-e)
    err (b+h*u) (c+h*v) (d+h*w) n (k+2*h) =
      err b c d n k + h*c*(err a b c (n-1) k - err c d e (n+1) k)
      + h^2*v*(u+v+w+2) := by
  dsimp [err]
  ring

theorem propagate (G : ℕ → ℕ → ℝ) (i p R : ℕ) (eps c B : ℝ) (hc : 0 ≤ c)
    (recBound : ∀ n, i ≤ n → n < i+p → ∀ j ≤ R,
      G n j ≤ eps + c * ∑ q ∈ range j, G (n+1) q)
    (lastBound : ∀ j ≤ R, G (i+p) j ≤ B) :
    ∀ j ≤ R, G i j ≤
      eps * (∑ s ∈ range p, (j.choose s : ℝ) * c^s)
      + B * (j.choose p : ℝ) * c^p := by
  have hockey (j s : ℕ) :
      (∑ q ∈ range j, (q.choose s : ℝ)) = (j.choose (s+1) : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add] <;> ring
  have column (j s : ℕ) :
      c * (∑ q ∈ range j, (q.choose s : ℝ) * c^s) =
        (j.choose (s+1) : ℝ) * c^(s+1) := by
    rw [← Finset.sum_mul, hockey, pow_succ]
    ring
  have series (j m : ℕ) :
      (∑ s ∈ range (m+1), (j.choose s : ℝ) * c^s) =
        c * (∑ q ∈ range j, ∑ s ∈ range m, (q.choose s : ℝ) * c^s) + 1 := by
    rw [Finset.sum_range_succ', Finset.sum_comm, Finset.mul_sum]
    simp only [column, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] <;> ring
  induction p generalizing i with
  | zero =>
      intro j hj
      simpa using lastBound j hj
  | succ p ih =>
      have hindex : i + 1 + p = i + p.succ := Nat.succ_add i p
      rw [← hindex] at recBound lastBound
      have tail := ih (i+1)
        (fun n hn hlt => recBound n (Nat.le_trans (Nat.le_succ i) hn) hlt)
        lastBound
      intro j hj
      have hi : i < i + 1 + p :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right (i+1) p)
      have terminal :
          (∑ q ∈ range j, B * (q.choose p : ℝ) * c^p) =
            B * (j.choose (p+1) : ℝ) * c^p := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hockey]
      calc
        G i j ≤ eps + c * ∑ q ∈ range j, G (i+1) q :=
          recBound i le_rfl hi j hj
        _ ≤ eps + c * ∑ q ∈ range j,
            (eps * (∑ s ∈ range p, (q.choose s : ℝ) * c^s)
              + B * (q.choose p : ℝ) * c^p) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hc)
          intro q hq
          exact tail q (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hq)) hj)
        _ = eps * (∑ s ∈ range (p+1), (j.choose s : ℝ) * c^s)
              + B * (j.choose (p+1) : ℝ) * c^(p+1) := by
          rw [Finset.sum_add_distrib, terminal, ← Finset.mul_sum, series j p,
            pow_succ c p]
          ring

end FreudArrays
