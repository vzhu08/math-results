import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
theorem CatalystHeight.candidate_filters
    (N H y b c L : ℝ) (hH : 0 < H) (hN : H < N)
    (hy : 3 ≤ y) (hb : 1 ≤ b) (hc : b ≤ c)
    (hcost : max (b*c + |N-y*b*c|) ((y+1)*c) ≤ H)
    (hL : 0 < L) (hl : L+1 ≤ y) (hr : L ≤ b) :
    let t := y+b+c
    let S := t-1
    let T := t-3*L
    let E := N+H-L^2*(t-2*L+1)
    N/H ≤ y ∧ N/H-1 ≤ b ∧ 1 ≤ T ∧ 27*(N-H) ≤ S^3 ∧ 0 ≤ E ∧
      (S-3*(y-1))^2 * S ≤ 4*(S^3-27*(N-H)) ∧
      ((y-L)*L*T ≤ 3*E ∨ (t-2*L-y)*L*T ≤ 3*E) := by
  dsimp only
  obtain ⟨habs, hcap⟩ := max_le_iff.mp hcost
  obtain ⟨hm,hp⟩ := abs_le.mp (show |N-y*b*c| ≤ H-b*c by linarith)
  have hbc : b*c ≤ H := by linarith [abs_nonneg (N-y*b*c)]
  have hlow : N-H ≤ (y-1)*(b*c) := by linarith only [hp]
  have hupp : (y+1)*b*c ≤ N+H := by linarith only [hm]
  have hz : 0 ≤ y-1 := by linarith
  have hbp : 0 ≤ b := by linarith
  have hcp : 0 ≤ c := by linarith
  have hsum : 0 ≤ y+b+c-1 := by linarith
  have hpair : 4*(b*c) ≤ (b+c)^2 := by linarith only [sq_nonneg (b-c)]
  have hquad : (y+b+c-1-3*(y-1))^2 * (y+b+c-1) ≤
      4*((y+b+c-1)^3-27*(N-H)) := by
    linarith only [hlow, mul_le_mul_of_nonneg_left hpair hz,
      mul_nonneg (sq_nonneg (y+b+c-1-3*(y-1))) (add_nonneg hbp hcp)]
  have ha : 0 ≤ y-L := by linarith
  have hu : 0 ≤ b-L := by linarith
  have hv : 0 ≤ c-L := by linarith
  have hl0 := hL.le
  have hprod : L*(y-L)*((b-L)+(c-L)) ≤ N+H-L^2*(y+b+c-2*L+1) := by
    linarith only [hupp, mul_nonneg (mul_nonneg ha hu) hv,
      mul_nonneg hl0 (mul_nonneg hu hv), mul_nonneg hu hv,
      mul_nonneg hl0 hu, mul_nonneg hl0 hv]
  refine ⟨(div_le_iff₀ hH).mpr ?_, sub_le_iff_le_add.mpr ((div_le_iff₀ hH).mpr ?_),
    ?_, ?_, ?_, hquad, ?_⟩
  · linarith only [hlow,mul_le_mul_of_nonneg_left hbc hz]
  · linarith only [hlow,mul_le_mul_of_nonneg_left hcap hbp,mul_nonneg hbp hcp]
  · linarith
  · linarith only [hquad,mul_nonneg (sq_nonneg (y+b+c-1-3*(y-1))) hsum]
  · exact le_trans (mul_nonneg (mul_nonneg hl0 ha) (add_nonneg hu hv)) hprod
  · by_cases h : 3*(y-L) ≥ y+b+c-3*L
    · right
      linarith only [hprod,mul_le_mul_of_nonneg_left h (mul_nonneg hl0 (add_nonneg hu hv))]
    · left
      have hh : y+b+c-3*L ≤ 3*((b-L)+(c-L)) := by linarith
      linarith only [hprod,mul_le_mul_of_nonneg_left hh (mul_nonneg ha hl0)]
