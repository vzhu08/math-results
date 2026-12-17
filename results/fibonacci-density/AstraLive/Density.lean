import AstraLive.Integers
import Mathlib.Analysis.Real.Sqrt

namespace FibSums.Gap

open Finset Filter Topology
open scoped Classical
noncomputable section

private theorem normalized {A : Finset ℤ} {C : ℕ} (ha : 0 < A.card)
    (hb : (fibPart A).card ≤ nonFib A + C*((nonFib A).sqrt+1)) :
    1 ≤ 2*ratio A + (C:ℝ)*(Real.sqrt (1/A.card) + 1/A.card) := by
  let r := nonFib A
  have hn : A.card ≤ 2*r + C*(r.sqrt+1) := by
    have hsub : (fibPart A).card ≤ A.card := card_filter_le _ _
    unfold r nonFib at *
    omega
  have hr : r ≤ A.card := Nat.sub_le _ _
  have hs : (r.sqrt:ℝ)^2 ≤ (A.card:ℝ) := by
    rw [sq]
    exact_mod_cast (Nat.sqrt_le r).trans hr
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast ha
  have ht : (r.sqrt:ℝ)/A.card ≤ Real.sqrt (1/A.card) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hp) hp,one_mul,sq (A.card:ℝ)]
    exact mul_le_mul_of_nonneg_right hs hp.le
  calc
    (1:ℝ) = A.card / (A.card:ℝ) := (div_self hp.ne').symm
    _ ≤ (2*(r:ℝ)+C*((r.sqrt:ℝ)+1))/A.card :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn) hp.le
    _ = 2*ratio A + (C:ℝ)*((r.sqrt:ℝ)/A.card + 1/A.card) := by
      unfold ratio r
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add ht le_rfl) (Nat.cast_nonneg _))

theorem lower_limit (A : ℕ → Finset ℤ) (hm : ∀ n, (diffs (A n)).card < (sums (A n)).card)
    (hg : Tendsto (fun n => (A n).card) atTop atTop) :
    (1:ℝ)/2 ≤ liminf (fun n => ratio (A n)) atTop := by
  obtain ⟨C,hC⟩ := finite_upper
  have hn : Tendsto (fun n => ((A n).card:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hz : Tendsto (fun n => (1:ℝ)/(A n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  let E (n : ℕ) := (C:ℝ)*(Real.sqrt (1/(A n).card) + 1/(A n).card)
  have he : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hz.sqrt.add hz).const_mul (C:ℝ)
  have bound (n : ℕ) : ratio (A n) ≤ 1 := by
    unfold ratio
    have hle : nonFib (A n) ≤ (A n).card := Nat.sub_le _ _
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast hle
  by_contra! h
  obtain ⟨w,hl,hu⟩ := exists_between h
  have ev := he.eventually (gt_mem_nhds (show 0 < 1-2*w by linarith))
  apply not_le_of_gt hl
  apply le_liminf_of_le
  · exact (isBoundedUnder_of_eventually_le (Eventually.of_forall bound)).isCoboundedUnder_ge
  filter_upwards [ev,hg.eventually (eventually_gt_atTop 0)] with n hs hp
  have h1 : 1 ≤ 2*ratio (A n) + E n := normalized hp (hC _ (hm n))
  change E n < 1-2*w at hs
  linarith

theorem sharp_density :
    IsLeast {x : ℝ | ∃ A : ℕ → Finset ℤ,
      (∀ n, (diffs (A n)).card < (sums (A n)).card) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      liminf (fun n => ratio (A n)) atTop = x} (1/2) := by
  obtain ⟨A,hm,hg,ht⟩ := half_limit
  refine ⟨⟨A,hm,hg,ht.liminf_eq⟩,?_⟩
  rintro _ ⟨B,hB,hg',rfl⟩
  exact lower_limit B hB hg'

end
end FibSums.Gap
