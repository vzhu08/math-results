import AstraLive.WaveNormalization
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace YoungRuns
open Set Filter
open scoped Topology InnerProductSpace

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : ℝ → E} {a b : ℕ → E}

theorem SingleExpansion.map (h : SingleExpansion u a b) (T : E →L[ℂ] F) :
    SingleExpansion (fun s => T (u s)) (fun n => T (a n)) (fun n => T (b n)) := by
  intro n
  have ht := (tendsto_const_nhds (x := ‖T‖)).mul (h n)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    exact div_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hs) _)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hs) _)
  simpa only [map_sub, map_sum, map_smul, map_add] using
    T.le_opNorm (u s - ∑ i ∈ Finset.range (n+1), (s : ℂ)^i • (a i + logValue s • b i))
end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : ℝ → E} {a b a' b' : ℕ → E}

theorem SingleExpansion.unique (h : SingleExpansion u a b) (h' : SingleExpansion u a' b') :
    a = a' ∧ b = b' := by
  have he (n k : ℕ) (v : E) := congrArg (fun p : Polynomial ℂ => p.coeff k)
    (congrFun (log_expansion_unique (h.map (innerSL ℂ v)).scalar
      (h'.map (innerSL ℂ v)).scalar) n)
  constructor
  · funext n
    have eq := he n 0 (a n - a' n)
    simp only [logLine_coeff, ite_true, innerSL_apply_apply] at eq
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, eq, sub_self]
  · funext n
    have eq := he n 1 (b n - b' n)
    simp only [logLine_coeff, one_ne_zero, ite_false, ite_true, innerSL_apply_apply] at eq
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, eq, sub_self]


end YoungRuns
