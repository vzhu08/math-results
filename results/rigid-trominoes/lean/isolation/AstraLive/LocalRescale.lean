import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace LocalPose
open Filter Topology


lemma rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : E → Prop)
    (h : ∀ (d : ℕ → ℝ) (w : ℕ → E) (v : E), (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) → Tendsto w atTop (𝓝 v) →
      (∀ n, P (d n • w n)) → v = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, ‖x‖ < ε → P x → x = 0 := by
  by_contra! hn
  obtain ⟨r,_,hpos,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hx hp hne using fun n => hn (r n) (hpos n)
  let u := fun n => ‖x n‖⁻¹ • x n
  have hd (n : ℕ) := norm_pos_iff.mpr (hne n)
  have hu (n : ℕ) : u n ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp [u,norm_smul,inv_mul_cancel₀ (hd n).ne']
  obtain ⟨v,hv,φ,hφ,hw⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq hu
  have ht : Tendsto (fun n => ‖x n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => (hd n).le) (fun n => (hx n).le)
  have hv0 := h (fun n => ‖x (φ n)‖) (u ∘ φ) v (fun n => hd _) (ht.comp hφ.tendsto_atTop)
    hw (fun n => by simpa only [u,Function.comp_apply,smul_inv_smul₀ (hd _).ne'] using hp (φ n))
  simp [hv0] at hv

end LocalPose
end
