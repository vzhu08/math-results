import AstraLive.Selection
import AstraLive.Tails

open Finset Filter Topology
namespace FamilyPacking

lemma force_distance {K : Type} [RCLike K] {F : Set (Finset ℕ)} {B : Set ℕ}
    {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hqp : q ≤ p)
    {x y : ℕ → K} (hs : Saturates F B (fun i => ‖x i‖ ^ p))
    (hy : Summable (B.indicator fun i => ‖y i‖ ^ q)) (r : ℝ) (hr : r < 1) :
    ∃ s ∈ F, r < ∑ i ∈ s, ‖x i - y i‖ ^ p := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hi : 0 < 1/p := one_div_pos.mpr hp'
  let R := (max r 0) ^ (1/p)
  have hR : R < 1 :=
    Real.rpow_lt_one (le_max_right _ _) (max_lt hr zero_lt_one) hi
  have hR' : 0 ≤ R := Real.rpow_nonneg (le_max_right _ _) _
  obtain ⟨t, ht, ht'⟩ := exists_between hR
  have ht0 : 0 < t := hR'.trans_lt ht
  obtain ⟨N, hN⟩ := small_tail hp' hq hqp hy (sub_pos.mpr ht)
    (by linarith : t - R < 1)
  obtain ⟨s, hsf, hsb, hm⟩ := hs N (t ^ p) (Real.rpow_lt_one ht0.le ht' hp')
  have hmass := Real.rpow_lt_rpow (Real.rpow_nonneg ht0.le _) hm hi
  rw [one_div, Real.rpow_rpow_inv ht0.le hp'.ne', ← one_div] at hmass
  have htri : (∑ i ∈ s, ‖x i‖ ^ p) ^ (1/p) ≤
      (∑ i ∈ s, ‖x i - y i‖ ^ p) ^ (1/p) + (∑ i ∈ s, ‖y i‖ ^ p) ^ (1/p) := by
    apply le_trans _ (Real.Lp_add_le_of_nonneg s (f := fun i => ‖x i - y i‖)
      (g := fun i => ‖y i‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
    apply Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) _ hi.le
    exact sum_le_sum fun i _ =>
      Real.rpow_le_rpow (norm_nonneg _) (norm_le_norm_sub_add _ _) hp'.le
  refine ⟨s, hsf, ?_⟩
  by_contra! h
  have hu : (∑ i ∈ s, ‖x i - y i‖ ^ p) ^ (1/p) ≤ R :=
    Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
      (h.trans (le_max_left r 0)) hi.le
  exact hmass.not_ge (htri.trans (by linarith [hN s hsb]))

theorem attainment_iff (K : Type) [RCLike K] {F : Set (Finset ℕ)}
    (hF : Family F) (B : Set ℕ) {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hqp : q ≤ p) :
    Attains K F B p q ↔ Packing F B := by
  have hp' := zero_lt_one.trans_le hp
  rw [packing_iff hF]
  constructor
  · exact from_attainment hF hp' hq
  · rintro ⟨w, hw, hs⟩
    let x (i : ℕ) : K := RCLike.ofReal ((w i) ^ p⁻¹)
    have hw0 (i : ℕ) : 0 ≤ w i := hw.1.1 i
    have hx : (fun i => ‖x i‖ ^ p) = w := by
      funext i
      unfold x
      rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (hw0 i) _),
        Real.rpow_inv_rpow (hw0 i) hp'.ne']
    refine ⟨x, ?_, ?_⟩
    · unfold Caps
      rw [hx]
      exact hw.2
    · intro y _ hy r hr
      have hx' : Saturates F B (fun i => ‖x i‖ ^ p) := hx.symm ▸ hs
      exact force_distance hp hq hqp hx' hy r hr

end FamilyPacking
