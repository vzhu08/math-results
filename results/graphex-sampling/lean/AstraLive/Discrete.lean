import AstraLive.Laws
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open Filter Topology
namespace VertexSample

/-- Indicator of the unlabelled isomorphism class represented by H. -/
def atom (H G : Graph) : ℝ := by
  classical
  exact if ∃ σ, rename σ G = H then 1 else 0

def InLaw (a : ℕ → Dist) (μ : Dist) : Prop :=
  ∀ H, Tendsto (fun n => a n (atom H)) atTop (𝓝 (μ (atom H)))

/-- Any choice of representatives is permitted. Multiple representatives'
weights add when tested against unlabelled observables. -/
def expectation (w : Graph → ℝ) : Dist := fun f => ∑' G, w G * f G

end VertexSample
