import AstraLive.Mixed
import AstraLive.Triple
import AstraLive.Union

namespace FibSums.Gap

open Finset Lacunary Charge
open scoped Classical
noncomputable section

theorem lacunary_gap {q : ℝ} (hq : 1 < q) :
    ∃ C : ℕ, ∀ u : ℕ → ℝ, Growth u q → ∀ (I : Finset ℕ) (B : Values),
      Disjoint (I.image u) B →
      let A := I.image u ∪ B
      I.card^2 + 2*I.card*B.card + 2*(plus A A).card ≤
        3*B.card^2 + 2*(diff A A).card + C*(I.card + cost B.card) := by
  obtain ⟨p⟩ := choose_scale hq
  obtain ⟨C,hc⟩ := mixed p
  obtain ⟨D,hd⟩ := charging hq
  let J := p.L*(1+p.L+2*p.L)
  let M := 12*p.K+9 + (4*J+1+2*C+D)
  refine ⟨M,fun u hu I B hdis => ?_⟩
  dsimp only
  have h₁ := internal p hu I
  have h₂ := hc u hu I B
  have h₃ := hd u hu I B
  have h₄ := union_diff (I.image u) B
  have h₅ := union_sum (I.image u) B
  rw [card_image_of_injective I (monotone p hu).injective] at h₅
  have h₆ := overlap_small p hu I B hdis
  have h₇ := Nat.mul_le_mul_left (4*J+1) (cost_le B.card)
  have h₈ : (12*p.K+9)*I.card + (4*J+1+2*C+D)*cost B.card ≤ M*(I.card+cost B.card) := by
    rw [mul_add M]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  unfold J at h₇ h₈
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem mstd {q : ℝ} (hq : 1 < q) :
    ∃ C : ℕ, ∀ u : ℕ → ℝ, Growth u q → ∀ (I : Finset ℕ) (B : Values),
      Disjoint (I.image u) B →
      let A := I.image u ∪ B
      (diff A A).card < (plus A A).card →
        I.card ≤ B.card + C*(B.card.sqrt+1) := by
  obtain ⟨C,hc⟩ := lacunary_gap hq
  refine ⟨C,fun u hu I B hdis => ?_⟩
  dsimp only
  intro he
  have hg := hc u hu I B hdis
  dsimp only at hg
  by_contra! hbad
  have hpos : 0 < I.card + 3*B.card := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_right hbad hpos
  have h₂ : I.card + cost B.card ≤ (B.card.sqrt+1)*(I.card+3*B.card) := by
    unfold cost
    nlinarith
  have h₃ := Nat.mul_le_mul_left C h₂
  linarith only [h₁,h₃,hg,he]

end
end FibSums.Gap
