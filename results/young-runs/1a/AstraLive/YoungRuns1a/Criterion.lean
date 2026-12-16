import AstraLive.YoungRuns1a.Parametrix

namespace YoungRuns1a
open Filter YoungRuns.Correction
open scoped Topology
noncomputable section

abbrev Data := YoungRuns.Correction ↥rapidSpace

/-- Data needed from the integrals, after normalizing on the right.
The vector e is the corrected residual. Its first-coordinate tail is b.
There is no recurrence or asymptotic assumption on the inverse. -/
structure WaveData (D : Data) where
  e : rapidSpace
  b : Lattice
  p : rapidSpace → ℂ
  v : rapidSpace → ℂ
  tail : e.val = tailDifference b
  tail_sq : ‖b‖^2 = cornerTailSq
  origin : p source = (cornerOrigin : ℂ)
  pairing : p e = (cornerPairing : ℂ)
  k_many : ∀ n j x y, 2 ≤ j → (D.K n x y).coeff j = 0
  k_low : ∀ n x y, n < 3 → (D.K n x y).coeff 1 = 0
  b_low : ∀ i y, i < 3 → D.B i y = 0
  k_first : ∀ x y, (D.K 3 x y).coeff 1 = p x * v y
  b_first : ∀ y, D.B 3 y = v y • e
  detected : ∃ y, v y ≠ 0

namespace WaveData

variable {D : Data} (W : WaveData D)

theorem constant (x y : rapidSpace) (W : WaveData D) :
    D.K 0 x y = Polynomial.C ((D.K 0 x y).coeff 0) := by
  ext j
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_C, ite_eq_right (by omega)]
    cases j with
    | zero => exact W.k_low 0 x y (by decide)
    | succ j => exact W.k_many 0 _ x y (by omega)

include W in
theorem leading_limit (h : D.Estimates actualPair) (x y : rapidSpace) :
    Tendsto (fun s => actualPair s x y) (𝓝[>] (0:ℝ)) (𝓝 ((D.K 0 x y).coeff 0)) := by
  have ht := h.expansion x y 0
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, div_one, poly_zero] at ht
  have he (z : ℂ) : (D.K 0 x y).eval z = (D.K 0 x y).coeff 0 := by
    conv => lhs; rw [W.constant x y]
    exact Polynomial.eval_C
  simp only [he] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using ht.norm)

private theorem ne_of_margin {f : ℝ → ℂ} {r c : ℝ} {z : ℂ}
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 z))
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f s‖ ≤ r) (h : r < c) :
    (c : ℂ) - z ≠ 0 := by
  have hn := le_of_tendsto hf.norm hb
  intro he
  rw [← sub_eq_zero.mp he, Complex.norm_real, Real.norm_eq_abs] at hn
  exact (not_le_of_gt h) ((le_abs_self _).trans hn)

def leading (h : D.Estimates actualPair) : D.LeadingData where
  d := 3
  hd := by decide
  o := source
  e := W.e
  h := W.p
  v := W.v
  k_many := W.k_many
  k_low := W.k_low
  b_low := W.b_low
  k_first := W.k_first
  b_first := W.b_first
  detected := W.detected
  at_origin := by
    rw [W.origin]
    exact ne_of_margin (W.leading_limit h source W.e)
      ((actual_margins W.e W.b W.tail W.tail_sq).mono fun _ h => h.1)
      (by linarith [corner_value_enclosures.1.1])
  coupling := by
    rw [W.pairing]
    exact ne_of_margin (W.leading_limit h W.e W.e)
      ((actual_margins W.e W.b W.tail W.tail_sq).mono fun _ h => h.2)
      (by linarith [corner_value_enclosures.2.1.1])

end WaveData

/-- Only estimates on K and L K are required, in scalar pairings
and in the unweighted lattice norm respectively. -/
theorem conjecture1a_of_wave_data {D : Data} (W : WaveData D) {K : ℝ → rapidSpace → Lattice}
    (ha : D.Approximation rapidSpace.subtype probe nearKernel K) :
    ¬ EventuallyPRecursive (fun n => (G n : ℂ)) := by
  intro hr
  have h : D.Estimates actualPair := ha.estimates inverse_growth local_left_inverse
  exact no_recurrence_of_product (d := 3) (by decide) (by norm_num : (0:ℝ) < 1/2)
    disk_moments h actual_symmetric (W.leading h) source_series (recurrence_range hr)

end
end YoungRuns1a
