import Mathlib.Tactic.Linarith
import AstraLive.Model

namespace ScoreLists

universe uI uS uL uR

variable {I : Type uI} {S : Type uS} {L : Type uL} {R : Type uR}
variable {n : ℕ} [Fintype I]

lemma mean_gap [Nonempty I] (δ : ℝ) (x y w : I → ℝ)
    (hw : 2 * δ ≤ mean w)
    (h : ∀ i : I, w i - δ ≤ y i - x i) :
    δ ≤ mean y - mean x := by
  have hc : 0 < (Fintype.card I : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      Finset.univ.sum (fun i : I => w i - δ) ≤
        Finset.univ.sum (fun i : I => y i - x i) :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm (Fintype.card I : ℝ) δ] at hsum
  unfold mean at hw ⊢
  rw [le_div_iff₀ hc, mul_assoc] at hw
  rw [← sub_div, le_div_iff₀ hc]
  linarith only [hw, hsum]

theorem detect [Nonempty I]
    (δ : ℝ) (hδ : 0 < δ)
    (X Y : S → I → ℝ) (sX sY : S) (w : I → ℝ)
    (hw : 2 * δ ≤ mean w)
    (hX : ∀ i : I, w i - δ ≤ Y sX i - X sX i)
    (hY : ∀ i : I, w i - δ ≤ Y sY i - X sY i)
    (left : L → TestList I S n) (right : R → TestList I S n)
    (win : L → R → Prop) (l : L) (r : R)
    (hsL : (left l).s = sX)
    (hsR : (right r).s = sY)
    (haL : (left l).a ≤ mean (X sX) + δ / 8)
    (haR : (right r).a ≤ 1 - mean (Y sY) + δ / 8)
    (htL : ∀ j : Fin n, X (left l).s ((left l).pos j) < (left l).t j)
    (htR : ∀ j : Fin n, (right r).t j ≤ Y (right r).s ((right r).pos j))
    (hwinL : ∀ r' : R, BadRight δ X (right r') → win l r')
    (hwinR : ∀ l' : L, BadLeft δ Y (left l') → ¬ win l' r) :
    (∃ j : Fin n, Y sX ((left l).pos j) - X sX ((left l).pos j) > δ / 8) ∨
    (∃ j : Fin n, Y sY ((right r).pos j) - X sY ((right r).pos j) > δ / 8) := by
  have gapX := mean_gap δ (X sX) (Y sX) w hw hX
  have gapY := mean_gap δ (X sY) (Y sY) w hw hY
  by_contra hnone
  have badL : BadLeft δ Y (left l) := by
    constructor
    · rw [hsL]
      linarith only [hδ, haL, gapX]
    · intro j
      have hsmall :
          Y sX ((left l).pos j) - X sX ((left l).pos j) ≤ δ / 8 :=
        le_of_not_gt (fun hj => hnone (Or.inl ⟨j, hj⟩))
      rw [← hsL] at hsmall
      linarith only [hsmall, htL j]
  have badR : BadRight δ X (right r) := by
    constructor
    · rw [hsR]
      linarith only [hδ, haR, gapY]
    · intro j
      have hsmall :
          Y sY ((right r).pos j) - X sY ((right r).pos j) ≤ δ / 8 :=
        le_of_not_gt (fun hj => hnone (Or.inr ⟨j, hj⟩))
      rw [← hsR] at hsmall
      linarith only [hsmall, htR j]
  exact hwinR l badL (hwinL r badR)

end ScoreLists
