import AstraLive.LogRemainder

noncomputable section
namespace YoungRuns

open Polynomial

/-- Normalized coefficient data of K and the positive-order part of T.
The shift represented by index i in the convolution is i+1. -/
structure Correction (V : Type) where
  A : ℕ → V → V
  B : ℕ → V → V
  K : ℕ → V → V → Polynomial ℂ

namespace Correction

variable {V : Type} (D : Correction V)

def poly (n : ℕ) (x y : V) : Polynomial ℂ :=
  D.K n x y - ∑ i ∈ Finset.range n, if _h : i < n then
    poly (n-(i+1)) x (D.A (i+1) y) + X * poly (n-(i+1)) x (D.B (i+1) y) else 0
termination_by n

def layer (x y : V) (i n : ℕ) :=
  D.poly n x (D.A (i+1) y) + X * D.poly n x (D.B (i+1) y)

theorem poly_rec (n : ℕ) (x y : V) :
    D.poly n x y + ∑ i ∈ Finset.range n, D.layer x y i (n-(i+1)) = D.K n x y := by
  rw [poly]
  have he : (∑ i ∈ Finset.range n, if _h : i < n then D.layer x y i (n-(i+1)) else 0) =
      ∑ i ∈ Finset.range n, D.layer x y i (n-(i+1)) :=
    Finset.sum_congr rfl fun i hi => dite_eq_left (Finset.mem_range.mp hi)
  unfold layer at *
  rw [he, sub_add_cancel]

@[simp] theorem poly_zero (x y : V) : D.poly 0 x y = D.K 0 x y := by
  simpa using D.poly_rec 0 x y

def trunc (x y : V) := logTrunc (fun n => D.poly n x y)
def kTrunc (x y : V) := logTrunc (fun n => D.K n x y)

theorem layer_eval (x y : V) (i n : ℕ) (s : ℝ) :
    logTrunc (D.layer x y i) n s =
      D.trunc x (D.A (i+1) y) n s + logValue s * D.trunc x (D.B (i+1) y) n s := by
  simp only [trunc, logTrunc, logTerm, layer, eval_add, eval_mul, eval_X, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, logValue]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem layer_step (x y : V) (n : ℕ) (s : ℝ) :
    (∑ i ∈ Finset.range (n+1),
        (s : ℂ)^(i+1) * logTrunc (D.layer x y i) (n+1-(i+1)) s) =
      (∑ i ∈ Finset.range n, (s : ℂ)^(i+1) * logTrunc (D.layer x y i) (n-(i+1)) s) +
      logTerm (n+1) (∑ i ∈ Finset.range (n+1), D.layer x y i (n+1-(i+1))) s := by
  simp only [logTerm, eval_finsetSum, Finset.mul_sum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n), ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    have hidx : n+1-(i+1) = n-(i+1)+1 := by omega
    have hp : (s : ℂ)^(i+1) * (s : ℂ)^(n+1-(i+1)) = (s : ℂ)^(n+1) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hidx] at hp ⊢
    unfold logTrunc
    rw [Finset.sum_range_succ, mul_add, logTerm, ← mul_assoc, hp]
  · simp [logTrunc, logTerm]

theorem trunc_identity (x y : V) (n : ℕ) (s : ℝ) :
    D.trunc x y n s + (∑ i ∈ Finset.range n, (s : ℂ)^(i+1) *
      logTrunc (D.layer x y i) (n-(i+1)) s) = D.kTrunc x y n s := by
  induction n with
  | zero => simp [trunc, kTrunc, logTrunc, D.poly_zero]
  | succ n ih =>
    rw [D.layer_step]
    unfold trunc kTrunc logTrunc at *
    rw [Finset.sum_range_succ (n := n+1), Finset.sum_range_succ (n := n+1),
      add_add_add_comm, ih]
    congr 1
    simp only [← D.poly_rec (n+1)]
    simp only [logTerm, eval_add, mul_add]

end Correction
end YoungRuns
