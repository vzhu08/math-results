import AstraLive.TriangularSeries

/-! Inversion in pointwise test pairings. A single spare order of the
correction T compensates for possible inverse growth like 1/s. -/
noncomputable section
namespace YoungRuns.Correction

open Filter Polynomial
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (D : Correction V) (R : ℝ → V → V →ₗ[ℂ] ℂ)

def summand (x y : V) (i : ℕ) (s : ℝ) :=
  (s : ℂ)^(i+1) * (R s x (D.A (i+1) y) + logValue s * R s x (D.B (i+1) y))

def residual (x y : V) (n : ℕ) (s : ℝ) :=
  R s x y + (∑ i ∈ Finset.range (n+1), D.summand R x y i s) - D.kTrunc x y n s

/-- These are estimates on the product with T and the initial growth
bound on R. They do not assume any expansion of R. -/
structure Estimates : Prop where
  product : ∀ x y n, atOrder n (D.residual R x y n)
  growth : ∀ x y, LogSmall 0 (fun s => (s : ℂ)^2 * R s x y)

variable {D R}

theorem Estimates.first (h : D.Estimates R) (x y : V) :
    LogSmall 0 (fun s => (s : ℂ) * R s x y) := by
  have ha := h.growth x (D.A 1 y)
  have hb := (h.growth x (D.B 1 y)).mul_log
  have hk := LogSmall.term 0 (D.K 0 x y)
  apply (((h.product x y 0).times_coordinate.sub (ha.add hb)).add hk).congr
  refine Eventually.of_forall fun s => ?_
  simp only [residual, kTrunc, logTrunc, Nat.zero_add, Finset.sum_range_one, summand, logTerm, logValue,
    pow_one, pow_zero]
  ring

private theorem high_summand (h : D.Estimates R) (x y : V) (n : ℕ) :
    LogSmall n (D.summand R x y n) := by
  have ha := h.first x (D.A (n+1) y)
  have hb := (h.first x (D.B (n+1) y)).mul_log
  apply ((ha.add hb).shift n).congr
  exact Eventually.of_forall fun s => by simp only [summand, pow_succ]; ring

theorem Estimates.balanced (h : D.Estimates R) (x y : V) (n : ℕ) :
    LogSmall n (fun s =>
      R s x y + (∑ i ∈ Finset.range n, D.summand R x y i s) - D.kTrunc x y n s) := by
  have ht := (h.product x y (n+1)).spare
  have hu := (high_summand h x y (n+1)).spare
  have hv := high_summand h x y n
  apply (((ht.sub hu).sub hv).add (LogSmall.term n (D.K (n+1) x y))).congr
  refine Eventually.of_forall fun s => ?_
  simp only [residual, kTrunc, logTrunc]
  rw [Finset.sum_range_succ (n := n+1), Finset.sum_range_succ (n := n+1),
    Finset.sum_range_succ (n := n)]
  ring

theorem Estimates.error (h : D.Estimates R) (x y : V) (n : ℕ) :
    LogSmall n (fun s => R s x y - D.trunc x y n s) := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    let v := fun i (s : ℝ) => (s : ℂ)^(i+1) *
      logTrunc (D.layer x y i) (n-(i+1)) s
    have herr (i : ℕ) (hi : i ∈ Finset.range n) :
        LogSmall n (fun s => D.summand R x y i s - v i s) := by
      have hi' := Finset.mem_range.mp hi
      have hlt : n-(i+1) < n := by omega
      have ha := ih _ hlt (D.A (i+1) y)
      have hb := (ih _ hlt (D.B (i+1) y)).mul_log
      have hd := (ha.add hb).shift (i+1)
      rw [Nat.add_sub_of_le (by omega : i+1 ≤ n)] at hd
      apply hd.congr
      exact Eventually.of_forall fun s => by simp only [v, summand, D.layer_eval]; ring
    have hs := LogSmall.sum (Finset.range n)
      (fun i s => D.summand R x y i s - v i s) herr
    apply ((h.balanced x y n).sub hs).congr
    refine Eventually.of_forall fun s => ?_
    simp only [v, Finset.sum_sub_distrib]
    rw [← D.trunc_identity x y n s]
    ring

theorem Estimates.expansion (h : D.Estimates R) (x y : V) :
    HasLogExpansion (fun s => R s x y) (fun n => D.poly n x y) :=
  fun n => (h.error x y n).plain

end YoungRuns.Correction
