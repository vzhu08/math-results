import AstraLive.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace Symm

lemma reflect_integral (f : ℝ → ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, f x) = ∫ x in Ioo (0 : ℝ) 1, f (1 - x) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left,
    sub_self, sub_zero]

lemma sine (n : ℕ) (x : ℝ) :
    Real.sin (((n : ℝ) * Real.pi) * (1 - x)) =
      sign n * Real.sin (((n : ℝ) * Real.pi) * x) := by
  rw [mul_sub, mul_one, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  unfold sign
  rw [pow_succ]
  ring

lemma vanished {y : ℝ → ℝ}
    (hy : MemLp y 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hs : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), y x = y (1 - x))
    (n : ℕ) (hn : sign n = -1) :
    (∫ x in Ioo (0 : ℝ) 1, y x * Real.sin (((n : ℝ) * Real.pi) * x)) = 0 := by
  let f := fun x => y x * Real.sin (((n : ℝ) * Real.pi) * x)
  have hf : Integrable f (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine IntegrableOn.mul_continuousOn_of_subset (K := Icc 0 1)
      (hy.integrable (by norm_num)) ?_ measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
    fun_prop
  have ha : (fun x => f (1 - x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] -f := by
    filter_upwards [hs] with x hx
    simp only [f, Pi.neg_apply]
    rw [sine, hn, ← hx]
    ring
  have he : (∫ x in Ioo (0 : ℝ) 1, f x) + (∫ x in Ioo (0 : ℝ) 1, f (1 - x)) = 0 := by
    rw [← integral_add hf (hf.neg.congr ha.symm)]
    refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Ioo (0 : ℝ) 1)) (G := ℝ))
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx, Pi.neg_apply, add_neg_cancel]
  rw [← reflect_integral f] at he
  change (∫ x in Ioo (0 : ℝ) 1, f x) = 0
  linarith

end Symm

theorem reflect_feasible {c T : ℝ} {y : ℝ → ℝ}
    (hy : MemLp y 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hs : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), y x = y (1 - x)) :
    let b := fun n : ℕ =>
      (∫ x in Ioo (0 : ℝ) 1, y x * Real.sin (((n : ℝ) * Real.pi) * x)) /
        ((n : ℝ) * Real.pi)
    ∀ μ, Feasible c b T μ → Feasible c b T (fun i => μ (!i)) := by
  intro b μ hμ
  refine ⟨fun i => hμ.1 (!i), fun n hn => ?_⟩
  have he := hμ.2 n hn
  change (∫ x, φ n x ∂μ true) + sign n * (∫ x, φ n x ∂μ false) = _
  rcases show sign n = 1 ∨ sign n = -1 from neg_one_pow_eq_or ℝ (n + 1) with h | h
  · rw [h, one_mul, add_comm]
    simpa only [h, one_mul] using he
  · have hb : b n = 0 := by
      unfold b
      rw [Symm.vanished hy hs n h, zero_div]
    simp only [h, hb, add_neg_cancel, zero_mul, zero_div, sub_zero, neg_one_mul] at he ⊢
    linarith

end HeatBoundary
