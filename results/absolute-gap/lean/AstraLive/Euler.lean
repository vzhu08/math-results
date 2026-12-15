import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

noncomputable section
open PowerSeries

namespace AbsoluteGap

abbrev R := PowerSeries ℚ

def theta (B : R) : R := X * derivative B

def dot {m : ℕ} (V Y : Fin m → R) : R := ∑ j, V j * Y j

def advance {m : ℕ} (D : R) (H : Fin m → Fin m → R)
    (k : ℕ) (V : Fin m → R) (l : Fin m) : R :=
  D * theta (V l) - k * theta D * V l + ∑ j, V j * H j l

-- p j i denotes [x^i] P_j(x-j), indexed from degree zero.
def shifted (p : ℕ → ℕ → ℚ) (d j n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (d+1), p j i * ((n+j : ℕ) : ℚ)^i

def weight (r : ℕ) (p : ℕ → ℕ → ℚ) (i : ℕ) : R :=
  ∑ j ∈ Finset.range (r+1), X^(r-j) * C (p j i)

def certificate {m : ℕ} (r d : ℕ) (p : ℕ → ℕ → ℚ) (D : R)
    (V : ℕ → Fin m → R) (l : Fin m) : R :=
  ∑ i ∈ Finset.range (d+1), D^(d-i) * weight r p i * V i l

end AbsoluteGap
