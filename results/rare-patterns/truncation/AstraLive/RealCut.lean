import AstraLive.Marks

noncomputable section
open Finset RangeTest
namespace SparseHits

open scoped Classical in
def Gates.keepReal (g : Gates) (L : ℝ) := g.I.filter fun i =>
  ∀ S ⊆ g.B i, S.Nonempty → g.ext S ≤ L * prob g.p S

def iterReal : Filter (ℝ × ℕ) := (Filter.atTop : Filter ℝ).curry Filter.atTop

end SparseHits
end
