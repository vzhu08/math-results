import AstraLive.Domination
import AstraLive.First
import AstraLive.Duality
import AstraLive.Moments

open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace Threshold

lemma dom_dual {c S C : ℝ} {b : ℕ → ℝ} (h : Dom c b S C) : Dual c b S := by
  intro q hq h0 hp
  have hneg : (Function.support (-q)).Finite := by
    apply hq.subset
    intro n hn
    simpa [Function.mem_support] using hn
  have hs := h (-q) hneg (by simp [h0])
  have hpoly (i : Bool) (s : ℝ) : poly (-q) i s = -poly q i s := by
    simp only [poly, Pi.neg_apply, mul_neg, neg_mul, tsum_neg]
  have hpart (i : Bool) : (∫ s in Icc 0 S, max (poly (-q) i s) 0) = 0 := by
    calc
      _ = ∫ _ in Icc (0:ℝ) S, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs'
        change max (poly (-q) i s) 0 = 0
        rw [hpoly, max_eq_right (neg_nonpos.mpr (hp i s hs'))]
      _ = 0 := by simp
  rw [hpart, hpart, add_zero, mul_zero] at hs
  simpa only [pair, Pi.neg_apply, neg_mul, tsum_neg, neg_nonpos] using hs

lemma measures {c S : ℝ} {b : ℕ → ℝ} (hS : 0 ≤ S) (h : Dual c b S) :
    ∃ μ, Feasible c b S μ := by
  obtain ⟨μ,hμ,-⟩ := realize hS False 0 le_rfl h (fun hf => hf.elim)
  exact ⟨μ,hμ⟩

lemma densities {c S C : ℝ} {b : ℕ → ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (h : Dom c b S C) :
    ∃ μ, Feasible c b S μ ∧ ∀ i, (μ i).AbsolutelyContinuous volume := by
  obtain ⟨μ,hμ,hac⟩ := realize hS True C hC (dom_dual h) (fun _ => h)
  exact ⟨μ,hμ,hac trivial⟩

end Threshold

/-- The least dual time is attained by measures. Every later positive time
admits absolutely continuous inputs, so the two thresholds coincide. -/
theorem threshold {c : ℝ} (hc : 0 < c) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hne : ∃ n, 0 < n ∧ rhs c b 0 n ≠ 0) :
    let times := {S : ℝ | 0 < S ∧ ∃ μ, Feasible c b S μ ∧
      ∀ i, (μ i).AbsolutelyContinuous volume}
    ∃ T : ℝ, 0 < T ∧ IsGLB times T ∧ (∃ μ, Feasible c b T μ) ∧
      (∀ S, 0 < S → S < T → ¬ ∃ μ, Feasible c b S μ) ∧
      (∀ S, 0 < S → S < T → ¬ Dual c b S) := by
  dsimp only
  obtain ⟨S, hS, C, _, hdom⟩ := dom_large hc hb
  obtain ⟨T, hT, hdual, hearly⟩ := dual_inf hb hne ⟨S, hS, Threshold.dom_dual hdom⟩
    (fun _ ht hd => Threshold.measures ht hd)
  obtain ⟨μ,hμ⟩ := Threshold.measures hT.le hdual
  have before : ∀ R, 0 < R → R < T → ¬ ∃ ν, Feasible c b R ν := by
    rintro R hR hRT ⟨ν,hν⟩
    exact hearly R hR hRT (Sep.feasible_dual hν)
  refine ⟨T, hT, ⟨?_, ?_⟩, ⟨μ,hμ⟩, before, hearly⟩
  · rintro R ⟨hR,ν,hν,-⟩
    exact le_of_not_gt fun hRT => before R hR hRT ⟨ν,hν⟩
  · intro L hL
    apply le_of_not_gt
    intro hTL
    obtain ⟨R,hTR,hRL⟩ := exists_between hTL
    have hR : 0 < R := hT.trans hTR
    obtain ⟨K,hK,hd⟩ := dom_later hc hT hμ (sub_pos.mpr hTR)
    rw [add_sub_cancel] at hd
    exact hRL.not_ge (hL ⟨hR, Threshold.densities hR.le hK hd⟩)

end HeatBoundary
