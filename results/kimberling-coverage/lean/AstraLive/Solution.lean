import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

namespace WalkEstimate

/-- Local counts at a rise immediately followed by fall j. -/
theorem peak (j s x u r m L G D h : ℚ)
    (n : m = r+j-1) (rises : r ≤ j+s-2)
    (split : L+G = r) (holes : h = x-1-L-D)
    (blocked : h ≤ j-1-G+s-1) (early : (x-2*s)/4-1 ≤ D)
    (skip : u ≤ m+r+2+h) (down : x ≤ m+j) :
    u ≤ 3*j+9*s/4+3*x/8 ∧ x ≤ 3*j+s := by
  constructor <;> linarith

/-- U, W, X sum the peaks and the first and last sources of their runs.
    A is the sum of all rise sources in the full prefix. -/
theorem finite_estimate (s R B k E P C J U W X A Qp Qc : ℚ)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hc : C ≤ k)
    (charge : X-s*P ≤ U-W) (multi : X-W ≤ (3*k+s)*(C+s))
    (localSum : U ≤ 3*J+9*s*P/4+3*X/8)
    (indices : (k-C)^2 ≤ 2*J)
    (deficit : Qp = 4*J+3*s*P-U) (positive : 0 ≤ Qp)
    (consecutive : C^2/2 ≤ Qc)
    (positions : (R+k)*(R+k+1)/2 ≤ A+2*k*(k+1)+3*s*k-Qp-Qc)
    (lengths : A-s*R+E*(E+1)/2 ≤ B) :
    ((R+k)*(R+k+1)+E*(E+1))/2 ≤
      B+s*R+195*k^2/98+(2+3*s)*k+3*s*(4*k+s)/13 := by
  have pe : 2*k^2-13*k*C-3*s*(4*k+s) ≤ 13*Qp := by
    linarith only [charge, multi, localSum, indices, deficit,
      sq_nonneg C, mul_le_mul_of_nonneg_left hc hs]
  have bound : k^2/98 ≤ Qp+Qc+3*s*(4*k+s)/13 := by
    by_cases h : k ≤ 7*C
    · have hplus : 0 ≤ 7*C+k := by linarith
      have hsize := mul_nonneg (sub_nonneg.mpr h) hplus
      linarith only [positive, consecutive, hsize, mul_nonneg hs hk, sq_nonneg s]
    · linarith only [pe, mul_le_mul_of_nonneg_left (le_of_not_ge h) hk,
        consecutive, sq_nonneg C, sq_nonneg k]
  linarith only [positions, lengths, bound]

/-- Complete the square for any cutoff within one of 49R/146, rounded down. -/
theorem cutoff (s R k B E : ℚ) (hs : 2 ≤ s) (hR : 4*s ≤ R)
    (lower : 49*R/146-1 ≤ k) (upper : k ≤ 49*R/146)
    (extra : 0 ≤ E)
    (h : ((R+k)*(R+k+1)+E*(E+1))/2 ≤
      B+s*R+195*k^2/98+(2+3*s)*k+3*s*(4*k+s)/13) :
    195*R^2/292 ≤ B+3*s*R := by
  have hs0 : 0 ≤ s := by linarith
  have hround := mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)
  have hscale := mul_le_mul_of_nonneg_left hR hs0
  have hk := mul_le_mul_of_nonneg_left upper hs0
  have hr : 0 ≤ R := by linarith
  have hcost := mul_le_mul_of_nonneg_right hs hr
  linarith only [h, extra, sq_nonneg E, hround, hscale, hk, upper, lower,
    hcost, hs, hR]

end WalkEstimate
