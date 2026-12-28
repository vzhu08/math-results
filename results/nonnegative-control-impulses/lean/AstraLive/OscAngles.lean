import AstraLive.OscBase
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

noncomputable section
namespace NonnegativeControl
open InnerProductGeometry

def arcSum (x : ℕ → ℂ) (M : ℕ) :=
  ∑ i ∈ Finset.range M, angle (x i) (x (i+1))

end NonnegativeControl
