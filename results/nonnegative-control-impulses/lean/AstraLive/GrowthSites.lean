import AstraLive.GrowthBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace NonnegativeControl
open MeasureTheory

lemma site_cos {w T : ℝ} (hw : 0 < w) (ht : 0 < T) :
    ∃ D : Finset ℝ, (0:ℝ) ∈ D ∧
      (∀ t, t ∈ D ↔ t ∈ Set.Icc 0 T ∧ Real.cos (w*t) = 1) ∧
      (D.card : ℝ)-1 ≤ w*T/(2*Real.pi) ∧ w*T/(2*Real.pi) < D.card := by
  let k := w*T/(2*Real.pi)
  let x := fun j : ℕ => (j:ℝ)*(2*Real.pi)/w
  have hi : Function.Injective x := by
    intro i j h
    exact Nat.cast_injective (mul_right_cancel₀ (by positivity : 2*Real.pi ≠ 0)
      ((div_left_inj₀ hw.ne').mp h))
  let D := (Finset.range (⌊k⌋₊ + 1)).image x
  have he (j : ℕ) : w*x j = j * (2*Real.pi) := mul_div_cancel₀ _ hw.ne'
  have hm (j : ℕ) : j ∈ Finset.range (⌊k⌋₊+1) ↔ x j ≤ T := by
    rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by unfold k; positivity)]
    unfold k x
    rw [div_le_iff₀ hw,le_div_iff₀ (by positivity),mul_comm T]
  have hD (t : ℝ) : t ∈ D ↔ t ∈ Set.Icc 0 T ∧ Real.cos (w*t) = 1 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨⟨by unfold x; positivity,(hm j).mp hj⟩,(Real.cos_eq_one_iff _).mpr ⟨j,?_⟩⟩
      simpa using (he j).symm
    · rintro ⟨h₁,h₂⟩
      obtain ⟨m,hm'⟩ := (Real.cos_eq_one_iff _).mp h₂
      have h0 : 0 ≤ (m:ℝ) := by
        by_contra! hneg
        nlinarith [Real.pi_pos,h₁.1]
      have hcast : ((m.toNat:ℕ):ℝ) = m := by
        exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)
      have h : x m.toNat = t := by
        apply mul_left_cancel₀ hw.ne'
        rw [he,hcast]
        linarith
      exact ⟨m.toNat,(hm _).mpr (h.trans_le h₁.2),h⟩
  refine ⟨D,(hD 0).mpr ⟨⟨le_rfl,ht.le⟩,by simp⟩,hD,?_⟩
  rw [show D.card = ⌊k⌋₊+1 by unfold D; rw [Finset.card_image_of_injective _ hi, Finset.card_range],
    Nat.cast_add,Nat.cast_one, add_sub_cancel_right]
  exact ⟨Nat.floor_le (by unfold k; positivity), Nat.lt_floor_add_one _⟩

end NonnegativeControl
