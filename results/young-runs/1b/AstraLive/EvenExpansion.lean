import AstraLive.SingleRecursion
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {a b : ℕ → E}

omit [NormedSpace ℂ E] in
private theorem sum_even (F : ℕ → E) (ho : ∀ i, F (2*i+1) = 0) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n+1), F j = ∑ i ∈ Finset.range (n+1), F (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (2*n+1),
      ho n, add_zero, ih, Finset.sum_range_succ _ (n+1), Nat.mul_succ]

theorem sqrt_right : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  exact Real.sqrt_pos.mpr hs

theorem SingleExpansion.sqrt (h : SingleExpansion f a b)
    (ho : ∀ i, a (2*i+1) = 0 ∧ b (2*i+1) = 0) :
    SingleExpansion (fun s => f (Real.sqrt s)) (fun i => a (2*i))
      (fun i => (1/2 : ℝ) • b (2*i)) := by
  intro n
  apply ((h (2*n)).comp sqrt_right).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  have hp : 0 < s := hs
  simp only [Function.comp_apply]
  rw [sum_even _ (fun i => by simp [(ho i).1,(ho i).2]), pow_mul, Real.sq_sqrt hp.le]
  have hl : logValue (Real.sqrt s) = logValue s * ((1/2 : ℝ) : ℂ) := by
    unfold logValue
    rw [Real.log_sqrt hp.le]
    push_cast
    ring
  simp only [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hp.le, hl,
    mul_smul, Complex.coe_smul]

end YoungRuns
