import AstraLive.OddRunEuler
import AstraLive.OddRunTableaux
import Mathlib.Analysis.Complex.Basic

namespace YoungRuns

/-- Conjecture 1b of Kauers–Zeilberger, arXiv:2006.10205v2, pages 6–7,
over complex polynomial coefficients and with an arbitrary finite prefix omitted. -/
def Conjecture1b : Prop :=
  ¬ EventuallyPRecursive (fun n => (H n : ℂ))

/-- Nonexistence of a homogeneous Euler equation for the ballot-word series
over complex coefficients, with length measured by the total number of letters. -/
def NoBallotEuler : Prop :=
  ¬ ∃ (r : ℕ) (q : ℕ → Polynomial ℂ), (∃ i ≤ r, q i ≠ 0) ∧
    (∑ i ∈ Finset.range (r + 1), PowerSeries.X ^ (3 * (r - i)) *
      evalEuler (q i) (stretch 3 (fun n => (Fintype.card (OddBallotWord n) : ℂ)))) = 0

end YoungRuns
