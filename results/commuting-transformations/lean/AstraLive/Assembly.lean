import AstraLive.Largest
import AstraLive.Ideal
import AstraLive.Split
import AstraLive.Units

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

theorem classification (hne : Nonempty X) : Claim X := by
  suffices h : ∀ n : ℕ, ∀ Y : Type, ∀ [Fintype Y] [DecidableEq Y],
      Nonempty Y → Fintype.card Y = n → Claim Y from h _ X hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y _ _ ne hn
    apply largest_to_all ne
    intro M hM hl
    obtain ⟨hi,hc⟩ := closure M hM hl
    by_cases hs : Fintype.card Y ≤ 2
    · exact small_case M hM hc hi ne hs
    have hn' : 3 ≤ Fintype.card Y := by omega
    by_cases h : ProperRetraction M
    · obtain ⟨e,he,hee,hk,hu⟩ := h
      apply split_case M hM e he hee hk hu _ product_bound
      intro Z _ _ hneZ hz
      exact ih _ (hz.trans_eq hn) Z hneZ rfl
    obtain ⟨hunit,hfixunit⟩ := unit_bound M hM hc hi
    by_cases hN : ∃ f ∈ M, ¬Function.Bijective f
    · obtain ⟨z,hz,hsg⟩ := common_sink M hM hc hi h hN ne
      exact ideal_case M hM hc hi hn' z hz hsg (hfixunit z hz) hN (arithmetic _ hn')
    have hsub : M ⊆ units M := by
      intro f hf
      refine mem_filter.mpr ⟨hf,?_⟩
      by_contra hh
      exact hN ⟨f,hf,hh⟩
    have hlt := (card_le_card hsub).trans_lt (hunit hn')
    obtain ⟨z⟩ := ne
    have hge := hl _ (star_example z).1
    rw [(star_example z).2] at hge
    exact False.elim (hlt.not_ge hge)

end CommutingTransformations
