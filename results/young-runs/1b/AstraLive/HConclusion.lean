import AstraLive.HCornerValues
import AstraLive.HTailExact

/-! Kauers–Zeilberger Conjecture 1b for the literal tableau cardinality.
The recurrence may start at any natural index and have complex polynomial
coefficients. -/
namespace YoungRuns1b
open YoungRuns1a
open YoungRuns (HJet WaveData HCorner)

theorem Setup.tail_norm (S : Setup) :
    ∃ b, S.e.val = YoungRuns.tailDifference b ∧ ‖b‖^2 = YoungRuns.cornerTailSqH := by
  obtain ⟨b,he,hb⟩ := S.tail
  rw [HJet.norm_exact,HJet.norm_interpret] at hb
  exact ⟨b,he,Complex.ofReal_injective hb⟩

theorem actual_data :
    ∃ (a : ℝ) (D : WaveData ↥rapidSpace), D.RankOne ∧
      D.Positive rapidSpace.subtype (candidate a) ∧ HCorner D rapidSpace.subtype := by
  obtain ⟨S⟩ := setup_exists
  obtain ⟨D,h,hp,ho,he,hh⟩ := S.data S.right_ne
  obtain ⟨b,hb,hv⟩ := S.tail_norm
  refine ⟨S.a,D,h,hp,?_,?_,?_,b,?_,hv.le⟩
  · rw [ho]
    rfl
  · rw [hh,ho,S.origin]
  · rw [hh,he,S.pairing]
  · rw [he]
    exact hb

end YoungRuns1b

namespace YoungRuns

theorem conjecture1b : Conjecture1b := by
  obtain ⟨_,_,hr,hp,hc⟩ := YoungRuns1b.actual_data
  exact conjecture1b_of_positive_data hr hp hc

theorem odd_tableau_count_not_p_recursive :
    ¬ ∃ (N r : ℕ) (p : ℕ → Polynomial ℂ),
      (∃ i ≤ r, p i ≠ 0) ∧
      ∀ n ≥ N, ∑ i ∈ Finset.range (r + 1),
        (p i).eval (n : ℂ) * (Fintype.card (OddTableau (n + i)) : ℂ) = 0 :=
  conjecture1b

end YoungRuns
