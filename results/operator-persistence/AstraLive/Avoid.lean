import AstraLive.Ramp
import AstraLive.Compact

noncomputable section
namespace Escape
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma approx {T : E ≃L[ℝ] E} {M a t : ℝ} {N : ℤ} {b z e l : E}
    (ht : 0 < t) (hc : 0 < t * (a * (N : ℝ))) (hz : ‖z‖ ≤ 1)
    (h : (T ^ (-N)) e = z - (a * (N : ℝ)) • b) (hl : l + t • e ∈ slice T M) :
    dist b ((t * (a * (N : ℝ)))⁻¹ • (T ^ (-N)) l) ≤ (M+t)/(t * (a * (N : ℝ))) := by
  have hh := hl (-N)
  rw [map_add,map_smul,h,smul_sub,smul_smul,← add_sub_assoc] at hh
  let C := t * (a * (N : ℝ))
  let v := (T ^ (-N)) l
  have htz : ‖t • z‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left hz ht.le).trans_eq (mul_one t)
  have hx : ‖C • b - v‖ ≤ M+t := by
    rw [norm_sub_rev]
    calc
      _ = ‖(v + t • z - C • b) - t • z‖ := by
        rw [add_sub_right_comm,add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hh htz)
  rw [dist_eq_norm, le_div_iff₀ hc, mul_comm, ← Real.norm_of_nonneg hc.le, ← norm_smul]
  rw [Real.norm_of_nonneg hc.le,smul_sub,smul_inv_smul₀ hc.ne']
  exact hx

theorem avoid [CompleteSpace E] (T : E ≃L[ℝ] E) (hs : shadowing T)
    (hi : ¬ FiniteDimensional ℝ E) (K : Set E) (hK : IsCompact K)
    (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    ∃ v : E, ‖v‖ < r ∧ ∀ k ∈ K, k + v ∉ slice T M := by
  by_contra! h
  apply hi
  apply compact_difference (C := slice T M) _ hK hr h
  apply TotallyBounded.isCompact_of_isClosed _ (slice_closed T M)
  obtain ⟨a,ha,ha'⟩ := endpoints T hs hM
  let t := r/2
  have ht : 0 < t := half_pos hr
  apply near_compacts
  intro d hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((M+t)/(d*t*a))
  have hpos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let N := (n : ℤ)
  have hN : (N : ℝ) = (n : ℝ) := by simp [N]
  let C := t * (a * (N : ℝ))
  have hc : 0 < C := by unfold C; rw [hN]; positivity
  have hd' : (M+t)/C < d := by
    rw [div_lt_iff₀ hc]
    unfold C
    rw [hN]
    have key := (div_lt_iff₀ (by positivity : 0 < d*t*a)).mp hn
    linarith
  let g := fun l => C⁻¹ • (T ^ (-N)) l
  refine ⟨g '' K,hK.image (continuous_const.smul (T ^ (-N)).continuous),?_⟩
  intro b hb
  obtain ⟨z,e,hz,he,he'⟩ := ha' b hb N
  have hv : ‖t • e‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    have h1 := mul_le_mul_of_nonneg_left he ht.le
    exact lt_of_le_of_lt h1 (by unfold t; linarith)
  obtain ⟨l,hl,hl'⟩ := h (t • e) hv
  exact ⟨g l,⟨l,hl,rfl⟩,lt_of_le_of_lt (approx ht hc hz he' hl') hd'⟩

end Escape
