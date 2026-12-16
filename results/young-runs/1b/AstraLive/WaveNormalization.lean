import AstraLive.ParametrixEstimates

/-! Single-log expansions of a parametrix before normalization.
The inverse of the constant correction is the only auxiliary inverse needed. -/
noncomputable section
namespace YoungRuns

open Filter Set Polynomial
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def SingleExpansion (f : ℝ → E) (a b : ℕ → E) : Prop :=
  ∀ n : ℕ, Tendsto (fun s : ℝ =>
    ‖f s - ∑ i ∈ Finset.range (n+1), (s : ℂ)^i • (a i + logValue s • b i)‖ / s^n)
      (𝓝[>] (0 : ℝ)) (𝓝 0)

def logLine (a b : ℂ) := C a + X * C b

theorem SingleExpansion.scalar {f : ℝ → ℂ} {a b : ℕ → ℂ}
    (h : SingleExpansion f a b) :
    HasLogExpansion f (fun n => logLine (a n) (b n)) := by
  intro n
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (h n).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  have hp : 0 < s := hs
  simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le,
    logLine, eval_add, eval_C, eval_mul, eval_X, logValue, smul_eq_mul]

theorem logLine_coeff (a b : ℂ) (j : ℕ) :
    (logLine a b).coeff j = if j = 0 then a else if j = 1 then b else 0 := by
  cases j with
  | zero => simp [logLine]
  | succ j => simp [logLine, coeff_C]

structure WaveData (V : Type) where
  A : ℕ → V → V
  B : ℕ → V → V
  P : ℕ → V → V → ℂ
  Q : ℕ → V → V → ℂ
  o : V
  e : V
  h : V → ℂ
  κ : ℂ
  input : V → ℂ

namespace WaveData
variable (D : WaveData V)

structure RankOne : Prop where
  bij : Function.Bijective (D.A 0)
  b_low : ∀ i y, i < 3 → D.B i y = 0
  q_low : ∀ i x y, i < 3 → D.Q i x y = 0
  b_first : ∀ y, D.B 3 y = (D.κ * D.input y) • D.e
  q_first : ∀ x y, D.Q 3 x y = D.h x * (D.κ * D.input y)
  k_ne : D.κ ≠ 0
  input_ne : D.input D.o ≠ 0

structure Estimates (embed : V →ₗ[ℂ] E) (test : V → E →L[ℂ] ℂ)
    (L : ℝ → E →L[ℂ] E) (K : ℝ → V → E) : Prop where
  paired : ∀ x y, SingleExpansion (fun s => test x (K s y))
    (fun i => D.P i x y) (fun i => D.Q i x y)
  product : ∀ y, SingleExpansion (fun s => L s (K s y))
    (fun i => embed (D.A i y)) (fun i => embed (D.B i y))
  at_zero : ∀ y, L 0 (K 0 y) = embed (D.A 0 y)
  p_zero : ∀ x y, D.P 0 x y = test x (K 0 y)

def preimage (y : V) := Function.invFun (D.A 0) y

def normalized : Correction V where
  A n y := D.A n (D.preimage y)
  B n y := D.B n (D.preimage y)
  K n x y := logLine (D.P n x (D.preimage y)) (D.Q n x (D.preimage y))

variable {D} {embed : V →ₗ[ℂ] E} {test : V → E →L[ℂ] ℂ}
    {L : ℝ → E →L[ℂ] E} {K : ℝ → V → E}

theorem RankOne.right (r : D.RankOne) (y : V) : D.A 0 (D.preimage y) = y :=
  Function.rightInverse_invFun r.bij.2 y

theorem Estimates.approximation (h : D.Estimates embed test L K) (r : D.RankOne) :
    D.normalized.Approximation embed test L (fun s y => K s (D.preimage y)) := by
  refine ⟨fun x y => (h.paired x (D.preimage y)).scalar, ?_⟩
  intro y n
  apply (h.product (D.preimage y) (n+1)).congr
  intro s
  rw [Finset.sum_range_succ', norm_sub_rev]
  simp only [Correction.vectorTrunc, normalized, r.right, r.b_low 0 _ (by decide), map_zero,
    smul_zero, add_zero, pow_zero, one_smul]
  rw [add_comm]

def RankOne.leading (r : D.RankOne)
    (ho : D.h D.o - D.P 0 D.o (D.preimage D.e) ≠ 0)
    (he : D.h D.e - D.P 0 D.e (D.preimage D.e) ≠ 0) :
    D.normalized.LeadingData where
  d := 3
  hd := by decide
  o := D.o
  e := D.e
  h := D.h
  v y := D.κ * D.input (D.preimage y)
  k_many n j x y hj := by
    simp only [normalized, logLine_coeff, ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega)]
  k_low n x y hn := by simp [normalized, logLine_coeff, r.q_low n _ _ hn]
  b_low i y hi := r.b_low i _ hi
  k_first x y := by simp [normalized, logLine_coeff, r.q_first]
  b_first y := r.b_first _
  detected := by
    refine ⟨D.A 0 D.o, ?_⟩
    rw [preimage, Function.leftInverse_invFun r.bij.1 D.o]
    exact mul_ne_zero r.k_ne r.input_ne
  at_origin := by simpa only [normalized, logLine_coeff, ite_true] using ho
  coupling := by simpa only [normalized, logLine_coeff, ite_true] using he

end WaveData
end YoungRuns
