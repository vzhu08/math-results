import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
namespace WirePlacement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At coincident sites one may take any unit direction. -/
lemma norming [Nontrivial E] (z : E) :
    ∃ p : E, ‖p‖ = 1 ∧ inner ℝ p z = ‖z‖ := by
  have h (x : E) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  by_cases hz : z = 0
  · obtain ⟨x,hx⟩ := exists_ne (0 : E)
    exact ⟨_, h x hx, by simp [hz]⟩
  refine ⟨_, h z hz, ?_⟩
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]

lemma project_spokes (x y p a b : E) (u v : Bool) (hp : ‖p‖ = 1)
    (hn : inner ℝ p (x-y) = ‖x-y‖) :
    ‖x-y‖ ≤ (‖x - (if u then a else b)‖ + ‖y - (if v then a else b)‖) +
      inner ℝ ((if u then p else 0) - (if v then p else 0)) (a-b) := by
  have h₁ := real_inner_le_norm p (x - (if u then a else b))
  have h₂ := real_inner_le_norm (-p) (y - (if v then a else b))
  rw [hp, one_mul, inner_sub_right] at h₁
  rw [norm_neg, hp, one_mul, inner_neg_left, inner_sub_right] at h₂
  rw [inner_sub_right] at hn
  cases u <;> cases v <;>
    simp [inner_sub_right] at h₁ h₂ ⊢ <;> linarith only [h₁,h₂,hn]

private lemma spoke_majorant (p z : E) (hp : ‖p‖ = 1) :
    ‖p-z‖ ≤ 1 - inner ℝ p z + ‖z‖^2/2 := by
  have h := norm_sub_sq_real p z
  rw [hp] at h
  linarith only [h, sq_nonneg (‖p-z‖-1)]

lemma save_spokes (p z : E) (u v : Bool) (hp : ‖p‖ = 1) :
    ‖p - (if u then z else -z)‖ + ‖-p - (if v then z else -z)‖ ≤
      (2 + ‖z‖^2) - 2 * inner ℝ ((if u then p else 0) - (if v then p else 0)) z := by
  have h₁ := spoke_majorant p (if u then z else -z) hp
  have h₂ := spoke_majorant (-p) (if v then z else -z) (by rwa [norm_neg])
  cases u <;> cases v <;> simp at h₁ h₂ ⊢ <;> linarith only [h₁,h₂]

lemma advantageous (V : E) (ρ W : ℝ) (hρ : 0 ≤ ρ) (hW : 0 < W) (h : ρ < ‖V‖) :
    ∃ z : E, W * (2 + ‖z‖^2) - 2 * inner ℝ V z + ρ * ‖z - -z‖ < W * 2 := by
  let d := (‖V‖-ρ)/W
  have hd : 0 < d := div_pos (sub_pos.mpr h) hW
  have hv := hρ.trans_lt h
  let z := (d/‖V‖) • V
  have hn : ‖z‖ = d := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hd hv),
      div_mul_cancel₀ _ hv.ne']
  have hi : inner ℝ V z = d * ‖V‖ := by
    unfold z
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ _ hv.ne']
  have h2 : ‖z - -z‖ = 2 * d := by
    rw [sub_neg_eq_add, ← two_smul ℝ z, norm_smul, Real.norm_eq_abs, hn, abs_of_pos (by norm_num)]
  refine ⟨z, ?_⟩
  rw [h2, hi, hn]
  have he : d * W = ‖V‖ - ρ := div_mul_cancel₀ _ hW.ne'
  linarith only [congrArg (fun x => x*d) he, mul_pos (sub_pos.mpr h) hd]

end WirePlacement
