import AstraLive.Laws

noncomputable section
open Filter
namespace VertexSample

def CauchyTV (a : ℕ → Dist) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
    ∀ f : Obs, InvTest f → (∀ G, |f G| ≤ C) → |a n f - a m f| ≤ ε

end VertexSample
