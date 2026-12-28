import AstraLive.SpinBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace SpectralGeometry.Spin

def angle (q i : ℤ) := Real.pi * (i : ℝ) / (q : ℝ)

def pole (q i : ℤ) := Real.cos (angle q (2*i))

def weight (q p s i : ℤ) := Real.cos (angle q ((p-s)*i))

def sn (q x k : ℤ) := Real.sin (angle q (2*x*k))

def gen (q p s : ℤ) (z : ℝ) :=
  (2 / (q : ℝ)) * ∑ j ∈ Finset.range q.toNat,
    let d := fun i => 1 - 2*z*pole q i + z^2
    (weight q p s j - z*weight q p (-s) j) / (d j * d (p*j))

def dbl (q p s : ℤ) (c : ℝ) :=
  ∑ j ∈ Finset.range q.toNat,
    if pole q j = c ∧ pole q (p*j) = c then weight q p s j else 0

def front (q p s : ℤ) (c : ℝ) :=
  ∑ j ∈ Finset.range q.toNat,
    if pole q j = c then weight q p s j / (c - pole q (p*j)) else 0

def back (q p s : ℤ) (c : ℝ) :=
  ∑ j ∈ Finset.range q.toNat,
    if pole q (p*j) = c then weight q p s j / (c - pole q j) else 0

def fiber (q k : ℤ) :=
  (Finset.range q.toNat).filter fun (j : ℕ) => pole q j = pole q k

end SpectralGeometry.Spin
