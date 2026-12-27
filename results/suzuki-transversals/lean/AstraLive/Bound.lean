import AstraLive.Fourier
import AstraLive.Spectral

open Finset
open scoped Classical
noncomputable section
namespace SuzukiTransversal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Apply each mode estimate and use vertical Parseval twice. -/
theorem graph_bound (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1))
    (hc : 8 ≤ Fintype.card F) (c : F) (w : F × F → ℝ) (hw : ∑ u, w u = 0) :
    (∑ u, (graphOp (2^(m+1)) c w u)^2) ≤
      ((Fintype.card F : ℝ)-1)^2 * ∑ u, w u ^ 2 := by
  have h8 : (8 : ℝ) ≤ Fintype.card F := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card F by linarith)
  rw [← energy m hq, mul_left_comm (Fintype.card F : ℝ), ← energy m hq, mul_sum]
  apply sum_le_sum
  intro k _
  rw [transform_graph m hq]
  by_cases hk : k = 0
  · subst k
    simp only [trivial_mode m c _ (trivial_transform m w hw), mul_pow, ← mul_sum]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith only [h8, sq_nonneg ((Fintype.card F : ℝ)-8)]
  · obtain ⟨hz,hr⟩ := ch_nontrivial m hq k hk
    exact mode_bound m c _ (ch_add m hq k) (ch_zero m k) hz hr _

end SuzukiTransversal
