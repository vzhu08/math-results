import AstraLive.YoungRuns1a.WavePairing

namespace YoungRuns1a
open Filter
open scoped ContDiff Topology
noncomputable section

abbrev Family := Cell → Local → ℂ

/-- One open set works for every scalar input with all moments. -/
def Regular (F : Family) : Prop :=
  ∀ᶠ q in 𝓝 (0:Local), ∀ v : Cell → ℂ, AllMoments v →
    Summable (fun p => v p * F p q) ∧
    ContDiffAt ℝ ∞ (fun u => ∑' p, v p * F p u) q

variable {F G : Family}

theorem Regular.zero : Regular 0 := by
  simp [Regular,contDiffAt_const]

theorem Regular.add (hF : Regular F) (hG : Regular G) : Regular (F+G) := by
  filter_upwards [eventually_eventually_nhds.mpr hF,eventually_eventually_nhds.mpr hG]
    with q hf hg
  intro v hv
  have hh := hf.self_of_nhds v hv
  have hi := hg.self_of_nhds v hv
  simp only [Pi.add_apply,mul_add]
  refine ⟨hh.1.add hi.1,(hh.2.add hi.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [hf,hg] with u hu hu'
  exact (hu v hv).1.tsum_add (hu' v hv).1

theorem Regular.sum {ι : Type} [Fintype ι] {A : ι → Family} (h : ∀ i, Regular (A i)) :
    Regular (fun p q => ∑ i, A i p q) := by
  classical
  suffices hs : ∀ s : Finset ι, Regular (∑ i ∈ s, A i) by
    simpa only [Finset.sum_apply] using (show
      Regular (fun p q => (∑ i, A i) p q) from hs Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Regular.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Regular.scale {a : Local → ℂ} (hF : Regular F) (ha : SmoothNear a) :
    Regular (fun p q => a q * F p q) := by
  filter_upwards [hF,ha] with q hf h
  intro v hv
  obtain ⟨hs,hc⟩ := hf v hv
  simp only [mul_left_comm (v _) (a _),tsum_mul_left]
  exact ⟨hs.mul_left _,h.mul hc⟩

def UnitNear (f : Local → ℂ) := SmoothNear f ∧ ∀ᶠ q in 𝓝 0, ‖f q‖ ≤ 1

variable {f g : Local → ℂ}

theorem UnitNear.mul (hf : UnitNear f) (hg : UnitNear g) :
    UnitNear (fun q => f q * g q) := by
  constructor
  · filter_upwards [hf.1,hg.1] with q h h'
    exact h.mul h'
  · filter_upwards [hf.2,hg.2] with q h h'
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans h'

theorem UnitNear.powers (hf : UnitNear f) (hg : UnitNear g) :
    Regular (fun p q => f q ^ p.1 * g q ^ p.2) := by
  obtain ⟨F,hF,hf'⟩ := hf.1.unit hf.2
  obtain ⟨G,hG,hg'⟩ := hg.1.unit hg.2
  filter_upwards [eventually_eventually_nhds.mpr hf',eventually_eventually_nhds.mpr hg',
    hf.2,hg.2] with q h₁ h₂ hn hm
  intro v hv
  constructor
  · have hs : Summable (fun p => ‖v p‖) := by simpa using hv 0
    apply hs.of_norm_bounded
    intro p
    rw [norm_mul,norm_mul,norm_pow,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) hn)).trans (pow_le_one₀ (norm_nonneg _) hm))
  · apply (smooth_powers hF hG hv).contDiffAt.congr_of_eventuallyEq
    filter_upwards [h₁,h₂] with u hu hu'
    simp only [evalPowers,hu,hu',smul_eq_mul,mul_comm (v _)]

theorem unit_turn (r : Order3) (i : Fin 3) :
    UnitNear (fun q => turn r i q.2) :=
  ⟨(angle_center _ _).near,Eventually.of_forall fun _ => (turn_norm _ _ _).le⟩

theorem unit_inverse_turn (r : Order3) (i : Fin 3) :
    UnitNear (fun q => (turn r i q.2)⁻¹) :=
  ⟨((angle_center _ _).inv one_ne_zero).near,Eventually.of_forall fun _ => by
    rw [norm_inv,turn_norm,inv_one]⟩

end
end YoungRuns1a
