import AstraLive.GrowthFocus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace NonnegativeControl
open Set Filter Topology

theorem thresholds (S : Finset ℂ) {η W : ℝ} (hη : 0 < η) :
    ∃ c : ℂ → ℝ, (∀ z, 0 < c z) ∧ (∀ z : ℂ, z.im = 0 → c z = 1) ∧
      ∀ u ∈ S, ∀ z ∈ S, u.im < z.im → z.im ≤ W → c z ≤ η*(W-u.im)*c u := by
  have h : ∀ᶠ k : ℝ in atTop, ∀ u ∈ S, ∀ z ∈ S, u.im < z.im → z.im ≤ W →
      Real.exp (-k * (z.im-u.im)) ≤ η*(W-u.im) := by
    refine (eventually_all_finset S).mpr fun u _ => (eventually_all_finset S).mpr fun z _ => ?_
    by_cases hz : u.im < z.im ∧ z.im ≤ W
    · have ht : Tendsto (fun k : ℝ => -k*(z.im-u.im)) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_mul_const (sub_pos.mpr hz.1)
      have hh := (Real.tendsto_exp_atBot.comp ht).eventually_lt_const
        (mul_pos hη (sub_pos.mpr (hz.1.trans_le hz.2)))
      exact hh.mono fun _ hr _ _ => hr.le
    exact Eventually.of_forall fun _ hu hv => (hz ⟨hu,hv⟩).elim
  obtain ⟨k,hk⟩ := h.exists
  refine ⟨fun z => Real.exp (-k*z.im), fun _ => Real.exp_pos _, fun z hz => by simp [hz], ?_⟩
  intro u hu z hz hlt hle
  have hh := hk u hu z hz hlt hle
  rwa [mul_sub,Real.exp_sub,div_le_iff₀ (Real.exp_pos _)] at hh

theorem buffer (S : Finset ℂ) (c : ℂ → ℝ) {η d K : ℝ}
    (hc : ∀ z, 0 < c z) (hη : 0 < η) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ 2 * Real.exp (-d*r) * K < 1 ∧
      ∀ u ∈ S, Real.exp (-d*r) ≤ η*c u := by
  have ht : Tendsto (fun r : ℝ => Real.exp (-d*r)) atTop (𝓝 0) :=
    by
      simp_rw [show ∀ r : ℝ, -d*r = -r*d from fun _ => by ring]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hd)
  have h₁ := ((ht.const_mul 2).mul_const K).eventually_lt_const (by norm_num : 2*(0:ℝ)*K < 1)
  have h₂ : ∀ᶠ r : ℝ in atTop, ∀ u ∈ S, Real.exp (-d*r) ≤ η*c u := by
    refine (eventually_all_finset _).mpr fun z _ => ?_
    exact (ht.eventually_lt_const (mul_pos hη (hc z))).mono fun _ h => h.le
  exact ((eventually_gt_atTop 0).and (h₁.and h₂)).exists

end NonnegativeControl
