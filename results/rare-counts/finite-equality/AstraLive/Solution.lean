import AstraLive.Edges
import AstraLive.Separate
import AstraLive.Bottom
import AstraLive.NoThird
import AstraLive.CombineOdds
import AstraLive.TwoGap

namespace StrongFKG

theorem finite_equality_classification (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1) (hm : MonotoneLevel F) :
    let s := fun i => labelMass ps F (.branch i)
    (∀ i j, i ≠ j → 0 < s i → 0 < s j →
      (totalGap ps F = 0 ↔
        (∀ a, a ≠ i → a ≠ j → s a = 0) ∧
        (∀ t, ¬ (influential ps.length (topOr F i) t ∧
          influential ps.length (topOr F j) t)))) ∧
    ((∀ i j, i ≠ j → s i = 0 ∨ s j = 0) →
      (totalGap ps F = 0 ↔ labelMass ps F .bottom * labelMass ps F .top = 0)) := by
  dsimp only
  constructor
  · intro i j hne hi hj
    constructor
    · intro he
      have edges := equality_edge_colors k ps F hp hm he
      have hoff := other_branches_zero k ps F hp i j hne hi hj he (by
        intro hd
        have hb := bottom_origin k ps F hp hm hd
        obtain ⟨hc, hx⟩ := witness_cover k ps.length F hm hb
          (fun t ht => (edges t ht).1)
        have hs := separate_witnesses k ps.length F (fun t ht => (edges t ht).2)
        exact disjoint_cover_product k ps F (witnessEvent F) hp hd hc hx hs)
      exact ⟨hoff, (two_gap_iff k ps F i j hne hp hm hoff).mp he⟩
    · rintro ⟨hoff, hdis⟩
      exact (two_gap_iff k ps F i j hne hp hm hoff).mpr hdis
  · intro hf
    exact few_branches_equality k _ _ (fun a => labelMass ps F (.branch a))
      (fun a => label_nonneg k ps F hp (.branch a)) hf

end StrongFKG
