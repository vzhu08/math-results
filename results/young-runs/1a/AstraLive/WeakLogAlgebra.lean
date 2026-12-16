import AstraLive.WeakLogSeries

noncomputable section
namespace YoungRuns

open Filter Set Polynomial
open scoped Topology ContDiff

variable {f g : ℝ → ℂ} {P Q : ℕ → Polynomial ℂ} {i n : ℕ}

theorem WeakLogExpansion.zero :
    WeakLogExpansion (fun _ => 0) (fun _ => 0) := by
  refine HasLogExpansion.weak ?_ (Eventually.of_forall fun _ => contDiffAt_const)
  intro N
  simp

theorem WeakLogExpansion.add (hf : WeakLogExpansion f P) (hg : WeakLogExpansion g Q) :
    WeakLogExpansion (fun x => f x + g x) (fun n => P n + Q n) := by
  refine ⟨?_, fun N => ((hf.error N).add (hg.error N)).congr ?_⟩
  · filter_upwards [hf.smooth, hg.smooth] with x h k
    exact h.add k
  apply Eventually.of_forall
  intro x
  simp only [logTrunc, logTerm, eval_add, mul_add, Finset.sum_add_distrib]
  ring

theorem WeakLogExpansion.scale (h : WeakLogExpansion f P) (c : ℂ) :
    WeakLogExpansion (fun x => c * f x) (fun n => C c * P n) := by
  refine ⟨?_, fun N => ((h.error N).scale c).congr ?_⟩
  · filter_upwards [h.smooth] with x hx
    exact contDiffAt_const.mul hx
  apply Eventually.of_forall
  intro x
  simp only [logTrunc, logTerm, eval_mul, eval_C, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem WeakLogExpansion.sum {ι : Type*} (s : Finset ι)
    {u : ι → ℝ → ℂ} {q : ι → ℕ → Polynomial ℂ}
    (h : ∀ i ∈ s, WeakLogExpansion (u i) (q i)) :
    WeakLogExpansion (fun x => ∑ i ∈ s, u i x) (fun n => ∑ i ∈ s, q i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WeakLogExpansion.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem x_mul_log_poly_zero (p : Polynomial ℂ) :
    Tendsto (fun x : ℝ => (x : ℂ) * p.eval (Real.log x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, mul_add]
    simpa only [add_zero] using hp.add hq
  | monomial k c =>
    have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).mul
      (tendsto_const_nhds (x := c * (-1) ^ k))
    rw [Complex.ofReal_zero, zero_mul] at hc
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    simp only [Function.comp_apply, neg_neg, Real.exp_log (show 0 < x from hx),
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, eval_monomial]
    calc
      _ = (x : ℂ) * (c * ((-(Real.log x : ℂ)) * -1) ^ k) := by rw [mul_pow]; ring
      _ = _ := by simp

theorem WeakSmall.lower (h : WeakSmall i f) (hn : n ≤ i) : WeakSmall n f := by
  refine ⟨h.smooth, fun w hw => ?_⟩
  have he := (h.limit w hw).mul
    ((Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.pow (i - n))
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
  have hη' := Complex.ofReal_ne_zero.mpr (ne_of_gt hη)
  rw [← pow_mul_pow_sub (η : ℂ) hn]
  field_simp

def logShift (i : ℕ) (P : ℕ → Polynomial ℂ) (n : ℕ) : Polynomial ℂ :=
  if i ≤ n then P (n-i) else 0

private theorem trunc_shift (h : i ≤ n) (x : ℝ) :
    logTrunc (logShift i P) n x = (x : ℂ) ^ i * logTrunc P (n-i) x := by
  unfold logTrunc
  rw [show n+1 = i + (n-i+1) by omega, Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range i, logTerm j (logShift i P j) x) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [logTerm, logShift, Nat.not_le.mpr (Finset.mem_range.mp hj)]
  rw [hz, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [logTerm, logShift, pow_add, mul_assoc]

theorem WeakLogExpansion.shift (h : WeakLogExpansion f P) (i : ℕ) :
    WeakLogExpansion (fun x => (x : ℂ) ^ i * f x) (logShift i P) := by
  have hs : SmoothRight (fun x => (x : ℂ) ^ i * f x) := by
    filter_upwards [h.smooth] with x hx
    exact (Complex.ofRealCLM.contDiff.contDiffAt.pow i).mul hx
  refine ⟨hs, fun N => ?_⟩
  by_cases hi : i ≤ N
  · have ht := (h.error (N-i)).shift i
    rw [Nat.add_sub_of_le hi] at ht
    apply ht.congr
    exact Eventually.of_forall fun x => by simp only [trunc_shift hi, mul_sub]
  have ht := ((h.error 0).shift i).lower (show N ≤ i+0 by omega)
  have hp : WeakSmall N (logTerm i (P 0)) := by
    apply WeakSmall.of_strong
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      exact smooth_logTerm hx _ _
    have he := (x_mul_log_poly_zero (P 0)).mul
      ((Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.pow (i-N-1))
    rw [zero_mul] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    have hx' := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    unfold logTerm
    rw [show i = N + (i-N-1) + 1 by omega, pow_succ, pow_add]
    field_simp
    rw [show N + (i-N-1) + 1 - N - 1 = i-N-1 by omega]
  apply (ht.add hp).congr
  refine Eventually.of_forall fun x => ?_
  have hz : logTrunc (logShift i P) N x = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    simp [logTerm, logShift, show ¬i ≤ j by omega]
  simp only [hz]
  simp [logTrunc, logTerm, mul_sub]

end YoungRuns
