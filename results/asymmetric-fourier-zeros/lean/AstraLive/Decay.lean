import AstraLive.Spread
import AstraLive.Packing
import Mathlib.Analysis.PSeries

open Set
noncomputable section
namespace AsymmetricFourier

namespace Decay

lemma index_bound {u : ℤ → ℝ} (hu : StrictMono u) (i : ℤ)
    {R : ℝ} (hzero : |u 0| ≤ R) (hi : |u i| ≤ R) (E : Finset ℝ)
    (hmem : ∀ x, x ∈ E ↔ x ∈ range u ∧ |x| ≤ R) :
    |(i : ℝ)| + 1 ≤ E.card := by
  let I := Finset.Icc (min i 0) (max i 0)
  have hmap : MapsTo u (I : Set ℤ) (E : Set ℝ) := by
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp (show j ∈ I from hj)
    refine (hmem _).mpr ⟨⟨j,rfl⟩,abs_le.mpr ⟨?_,?_⟩⟩
    · apply le_trans _ (hu.monotone hl)
      rcases min_choice i 0 with e|e <;> rw [e]
      · exact (abs_le.mp hi).1
      · exact (abs_le.mp hzero).1
    · apply le_trans (hu.monotone hr)
      rcases max_choice i 0 with e|e <;> rw [e]
      · exact (abs_le.mp hi).2
      · exact (abs_le.mp hzero).2
  have hcard := Finset.card_le_card_of_injOn u hmap hu.injective.injOn
  have he : (I.card : ℤ) = |i| + 1 := by
    unfold I
    rw [Int.card_Icc_of_le _ _ (by omega)]
    rcases le_total i 0 with h|h
    · rw [abs_of_nonpos h, min_eq_left h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, min_eq_right h, max_eq_left h]; ring
  have hl : |i| + 1 ≤ (E.card : ℤ) := he.ge.trans (by exact_mod_cast hcard)
  exact_mod_cast hl

lemma growth {u : ℤ → ℝ} (hu : StrictMono u) {s : ℝ → ℝ} (hm : MonotoneOn s (Ici 0))
    {α C K : ℝ} (ha : 0 < α) (hc : 0 < C) (hk : 0 < K)
    (hg : ∀ x : ℝ, 0 ≤ x → s x ≤ K * max 1 x) (hs : Spread s (range u) α C) :
    ∃ B : ℝ, ∀ i : ℤ, |(i : ℝ)| + 1 ≤ B * (rad (u i))^2 := by
  let A := 1 + rad (u 0)
  let H := C + K
  have hH : 0 < H := add_pos hc hk
  refine ⟨2 * H * A^2 / α + 1, ?_⟩
  intro i
  let R := A * rad (u i)
  have h₁ := rad_one (u i)
  have h₂ := rad_one (u 0)
  have hRi : rad (u i) ≤ R := le_mul_of_one_le_left (rad_pos _).le
    (by unfold A; linarith)
  have hR0 : rad (u 0) ≤ R :=
    le_trans (by unfold A; linarith : rad (u 0) ≤ A)
      (le_mul_of_one_le_right (by unfold A; linarith) h₁)
  have hR1 := h₁.trans hRi
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hC : max C (s R) ≤ H * R := by
    apply max_le
    · exact (le_add_of_nonneg_right hk.le).trans (le_mul_of_one_le_right hH.le hR1)
    · have h := hg R hR.le
      rw [max_eq_right hR1] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) hR.le)
  let F := {x | x ∈ range u ∧ |x| ≤ R}
  have hw : 0 < α / (H * R) := by positivity
  obtain ⟨E,hE,hcard⟩ := packed F hR.le hw (fun _ hx => hx.2) (by
    intro x hx y hy hne
    apply (div_le_iff₀' (mul_pos hH hR)).mpr
    exact (hs.bound hm hx.1 hy.1 hx.2 hy.2 hne).trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _)))
  have hz : |u 0| ≤ R := (le_add_of_nonneg_left zero_le_one).trans hR0
  have hi : |u i| ≤ R := (le_add_of_nonneg_left zero_le_one).trans hRi
  apply (index_bound hu i hz hi E hE).trans
  apply hcard.trans
  have he : 2 * R * (α / (H*R))⁻¹ = 2 * H * A^2 / α * rad (u i)^2 := by
    rw [inv_div]
    unfold R
    ring
  rw [he, add_mul, one_mul]
  exact add_le_add_right (one_le_pow₀ h₁) _

lemma inv_square : Summable (fun i : ℤ => 1 / (|(i:ℝ)| + 1)^2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < 2 by norm_num))
  apply Summable.of_nat_of_neg <;> simpa using h

end Decay

theorem decay {u : ℤ → ℝ} (hu : StrictMono u) {s : ℝ → ℝ} (hm : MonotoneOn s (Set.Ici 0))
    {α C K : ℝ} (ha : 0 < α) (hc : 0 < C) (hk : 0 < K)
    (hg : ∀ x : ℝ, 0 ≤ x → s x ≤ K * max 1 x) (hs : Spread s (Set.range u) α C) :
    Summable (fun x : Set.range u => ((rad x : ℝ)^4)⁻¹) := by
  obtain ⟨B,hB⟩ := Decay.growth hu hm ha hc hk hg hs
  apply (Equiv.ofInjective u hu.injective).summable_iff.mp
  refine Summable.of_nonneg_of_le (fun i => inv_nonneg.mpr (pow_nonneg (rad_pos _).le _))
    ?_ (Decay.inv_square.mul_left (B^2))
  intro i
  change (rad (u i) ^ 4)⁻¹ ≤ B^2 * (1 / (|(i:ℝ)| + 1)^2)
  rw [← one_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ (pow_pos (rad_pos _) _) (by positivity),
    one_mul, show B^2 * rad (u i)^4 = (B * rad (u i)^2)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (hB i) 2

end AsymmetricFourier
