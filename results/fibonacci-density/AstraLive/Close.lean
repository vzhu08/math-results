import AstraLive.Spacing
import AstraLive.Translate

namespace FibSums.Lacunary

open Finset
noncomputable section
open scoped Classical

private theorem combine {I α : Type*} [Fintype I] (E : Finset α) (D : I → Finset α)
    (h : ∀ x ∈ E, ∃ i, x ∈ D i) (C : ℕ) (hb : ∀ i, (D i).card^2 ≤ C) :
    E.card^2 ≤ (Fintype.card I)^2 * C := by
  have sub : E ⊆ univ.biUnion D := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  calc
    _ ≤ (∑ i, (D i).card)^2 :=
      Nat.pow_le_pow_left ((card_le_card sub).trans card_biUnion_le) _
    _ ≤ Fintype.card I * ∑ i, (D i).card^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℕ)) (fun i => (D i).card)
    _ ≤ Fintype.card I * ∑ _ : I, C := Nat.mul_le_mul_left _ (sum_le_sum fun i _ => hb i)
    _ = _ := by simp [sq,mul_assoc]

theorem close_labels {q : ℝ} (hq : 1 < q) (K : ℕ) :
    ∃ C : ℕ, ∀ u : ℕ → ℝ, Growth u q → ∀ (B : Finset ℝ) (f : ℝ → ℝ),
      Function.Injective f → (hits B f (close u K)).card^2 ≤ C*B.card^3 := by
  obtain ⟨p⟩ := choose_scale hq
  obtain ⟨m,hm,hg⟩ := spacing p
  obtain ⟨C,hC⟩ := translates (q := 2) (by norm_num)
  refine ⟨(Fintype.card (Bands K m))^2 * C, fun u hu B f hf => ?_⟩
  let D (w : Bands K m) := hits B f (Set.range (band u w))
  rw [mul_assoc]
  apply combine _ D
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    obtain ⟨w,hw⟩ := covered hm _ h'
    exact ⟨w,mem_filter.mpr ⟨h,hw⟩⟩
  intro w
  have ht : Growth (band u w) 2 := hg u hu _ _ _
  simpa only [zero_add] using hC _ ht B f hf 0

end
end FibSums.Lacunary
