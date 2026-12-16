import AstraLive.YoungRuns1a.Fill
import AstraLive.YoungRuns1a.Moments

namespace YoungRuns1a
open MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section

theorem alternant_norm (p : Cell) (θ : Angle) : ‖alternant p θ‖ ≤ 6 := by
  unfold alternant
  refine (norm_sum_le _ _).trans ?_
  simp [sign3_norm, mode_norm, card_order3]

theorem alternant_continuous (p : Cell) : Continuous (alternant p) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (mode_continuous _)

def signalTerm (u : Lattice) (p : Cell) (θ : Angle) :=
  u.val (liftCell p) * conj (alternant p θ)

def signal (u : Lattice) (θ : Angle) := ∑' p, signalTerm u p θ

variable {u v : Lattice}

theorem signal_majorant (hu : Rapid u) :
    Summable (fun p => ‖u.val (liftCell p)‖ * 6) := by
  have h : Summable (fun x => ‖u.val x‖) := by simpa using rapid_moments hu 0
  exact (h.comp_injective lift_injective).mul_right 6

theorem signal_dom (u : Lattice) (p : Cell) (θ : Angle) :
    ‖signalTerm u p θ‖ ≤ ‖u.val (liftCell p)‖ * 6 := by
  rw [signalTerm, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (alternant_norm _ _) (norm_nonneg _)

theorem signal_summable (hu : Rapid u) (θ : Angle) :
    Summable (fun p => signalTerm u p θ) :=
  (signal_majorant hu).of_norm_bounded (fun p => signal_dom u p θ)

theorem signalTerm_continuous (u : Lattice) (p : Cell) : Continuous (signalTerm u p) :=
  continuous_const.mul (Complex.continuous_conj.comp (alternant_continuous _))

theorem signal_continuous (hu : Rapid u) : Continuous (signal u) :=
  continuous_tsum (signalTerm_continuous _) (signal_majorant hu) (signal_dom _)

theorem signal_add (hu : Rapid u) (hv : Rapid v) (θ : Angle) :
    signal (u+v) θ = signal u θ + signal v θ := by
  rw [signal, signal, signal, ← (signal_summable hu θ).tsum_add (signal_summable hv θ)]
  simp only [signalTerm, lp.coeFn_add, Pi.add_apply, add_mul]

theorem signal_scale (u : Lattice) (c : ℂ) (θ : Angle) :
    signal (c • u) θ = c * signal u θ := by
  rw [signal, signal, ← tsum_mul_left]
  apply tsum_congr
  intro p
  exact mul_assoc _ _ _

theorem signal_finite (hu : FiniteInput u) : signal u = dual u := by
  obtain ⟨s,h⟩ := hu.covers
  funext θ
  rw [h.dual, signal]
  apply tsum_eq_sum
  intro p hp
  have he := h (liftCell p) (by simpa only [Finset.mem_image_of_mem,
    Finset.mem_image, lift_injective.eq_iff, exists_eq_right] using hp)
  rw [projected_val] at he
  rw [signalTerm, he, zero_mul]

theorem integrate_series {ι : Type*} [Countable ι] {f : ι → Angle → ℂ} {b : ι → ℝ}
    (hf : ∀ p, Continuous (f p)) (hb : Summable b) (he : ∀ p θ, ‖f p θ‖ ≤ b p)
    {g : Angle → ℂ} (hg : Continuous g) :
    HasSum (fun p => ∫ θ, f p θ * g θ ∂torus) (∫ θ, (∑' p, f p θ) * g θ ∂torus) := by
  simp only [← tsum_mul_right]
  refine hasSum_integral_of_summable_integral_norm
    (fun p => integrable_torus ((hf p).mul hg)) ?_
  refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) ?_
    (hb.mul_right (∫ θ, ‖g θ‖ ∂torus))
  intro p
  rw [← integral_const_mul]
  apply integral_mono (integrable_torus ((hf p).mul hg).norm)
    ((integrable_torus hg.norm).const_mul _)
  intro θ
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (he p θ) (norm_nonneg _)

end
end YoungRuns1a
