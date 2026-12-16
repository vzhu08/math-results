import AstraLive.EulerDisk
import AstraLive.AffineEuler

noncomputable section
namespace YoungRuns

open Filter Set LogObstruction
open scoped Topology

/-- The stretched generating function in the affine critical coordinate. -/
def criticalSeries (d : ℕ) (c : ℝ) (a : ℕ → ℂ) :=
  reflectAt c (realSeries (stretch d a))

variable {a : ℕ → ℂ} {d : ℕ} {c : ℝ}

theorem criticalSeries_smooth (hc : 0 < c) (hs : DiskMoments (stretch d a) c) :
    SmoothRight (criticalSeries d c a) := by
  filter_upwards [Ioo_mem_nhdsGT hc] with x hx
  exact reflect_smooth hs.smooth hx

/-- A tail recurrence forces a nonzero finite Euler operator in the local
coordinate s = c - t. The stretch d is arbitrary and positive. -/
theorem recurrence_to_local_euler (hd : 0 < d) (hc : 0 < c)
    (hs : DiskMoments (stretch d a) c) (h : EventuallyPRecursive a) :
    ∃ P, (∃ i, P i ≠ 0) ∧ LocalEulerEquation P (criticalSeries d c a) := by
  obtain ⟨r, q, ⟨j, hj, hq⟩, eq⟩ := recurrence_to_stretched_euler a hd h
  let s := Finset.range (r+1)
  let e := fun i => d * (r-i)
  have hi : InjOn e (s : Set ℕ) := by
    intro i h₁ j h₂ he
    have h₁' := Finset.mem_range.mp h₁
    have h₂' := Finset.mem_range.mp h₂
    have hsub : r-i = r-j := Nat.eq_of_mul_eq_mul_left hd he
    omega
  have hode := interval_ode_of_euler s e q hi
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hq⟩ hs.smooth (hs.euler s e q eq)
  exact hode.local_euler hc hs.smooth

theorem no_recurrence_of_expansion (hd : 0 < d) (hc : 0 < c)
    (hs : DiskMoments (stretch d a) c)
    {V : Type} [AddCommGroup V] [Module ℂ V] (D : Expansion ℂ V)
    {Q : ℕ → Polynomial ℂ} (hQ : logCoeffs Q = scalar D)
    (h : HasLogExpansion (criticalSeries d c a) Q) : ¬ EventuallyPRecursive a := by
  intro hr
  obtain ⟨P, hp, eq⟩ := recurrence_to_local_euler hd hc hs hr
  exact no_local_euler D (criticalSeries_smooth hc hs) h hQ hp eq

end YoungRuns
