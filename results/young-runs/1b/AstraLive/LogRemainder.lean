import AstraLive.WeakLogAlgebra

/-! Pointwise estimates for expanding a product with logarithmic coefficients.
One spare power controls every fixed power of the logarithm. -/
noncomputable section
namespace YoungRuns

open Filter Set Polynomial
open scoped Topology

def logValue (s : ℝ) := (Real.log s : ℂ)
def atOrder (n : ℕ) (f : ℝ → ℂ) :=
  Tendsto (fun s : ℝ => f s / (s : ℂ)^n) (𝓝[>] (0 : ℝ)) (𝓝 0)

def LogSmall (n : ℕ) (f : ℝ → ℂ) :=
  ∀ p : Polynomial ℂ, atOrder n (fun s => f s * p.eval (logValue s))

variable {n : ℕ} {f g : ℝ → ℂ}

theorem LogSmall.plain (h : LogSmall n f) : atOrder n f := by
  simpa using h 1

theorem LogSmall.congr (h : LogSmall n f) (e : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    LogSmall n g := by
  intro p
  unfold atOrder
  apply (h p).congr'
  filter_upwards [e] with x hx
  rw [hx]

theorem LogSmall.add (hf : LogSmall n f) (hg : LogSmall n g) :
    LogSmall n (fun s => f s + g s) := by
  intro p
  have h := (hf p).add (hg p)
  simpa only [atOrder, add_mul, add_div, add_zero] using h

theorem LogSmall.sub (hf : LogSmall n f) (hg : LogSmall n g) :
    LogSmall n (fun s => f s - g s) := by
  intro p
  have h := (hf p).sub (hg p)
  simpa only [atOrder, sub_mul, sub_div, sub_zero] using h

theorem LogSmall.sum (I : Finset ℕ) (u : ℕ → ℝ → ℂ)
    (h : ∀ i ∈ I, LogSmall n (u i)) : LogSmall n (fun s => ∑ i ∈ I, u i s) := by
  intro p
  have hl := tendsto_finsetSum I fun i hi => h i hi p
  simpa only [atOrder, Finset.sum_mul, Finset.sum_div, Finset.sum_const_zero] using hl

theorem LogSmall.mul_log (h : LogSmall n f) :
    LogSmall n (fun s => logValue s * f s) := by
  intro p
  convert h (X * p) using 2
  simp only [eval_mul, eval_X]
  ring

theorem LogSmall.shift (h : LogSmall n f) (i : ℕ) :
    LogSmall (i+n) (fun s => (s : ℂ)^i * f s) := by
  intro p
  unfold atOrder
  apply (h p).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  have hs' := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  rw [pow_add]
  field_simp

theorem atOrder.spare (h : atOrder (n+1) f) : LogSmall n f := by
  intro p
  have hl := h.mul (x_mul_log_poly_zero p)
  rw [zero_mul] at hl
  unfold atOrder
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  have hs' := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  simp only [pow_succ, logValue]
  field_simp

theorem LogSmall.spare (h : LogSmall (n+1) f) : LogSmall n f := h.plain.spare

theorem LogSmall.term (n : ℕ) (p : Polynomial ℂ) :
    LogSmall n (logTerm (n+1) p) := by
  intro q
  unfold atOrder
  apply (x_mul_log_poly_zero (p*q)).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  have hs' := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  simp only [logTerm, pow_succ, logValue, eval_mul]
  field_simp

theorem atOrder.times_coordinate (h : atOrder n f) :
    LogSmall n (fun s => (s : ℂ) * f s) := by
  apply atOrder.spare
  unfold atOrder
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  have hs' := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  rw [pow_succ]
  field_simp

end YoungRuns
