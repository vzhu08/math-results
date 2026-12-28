import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section
namespace Kohn

def wt (q : Bool) (u v : ℂ) : ℂ :=
  if u = v then (if q then u⁻¹ else 0) else (if q then 0 else (u-v)⁻¹)

def edge (q : Bool) (w v x y : ℂ) : ℂ :=
  (if w = x ∧ v = y then wt q w v else 0) +
  (if v = x ∧ w = y ∧ w ≠ v then wt q v w else 0)

def mass (k t : ℕ) (z : ℂ) (q : Bool) (x y : ℂ) : ℂ :=
  (∑ i ∈ Finset.range k,
    (edge q (z^i) ((z^i)^t) x y + edge q (z^i) ((z^i)^t) y⁻¹ x⁻¹)) / (k : ℂ)

end Kohn
