import AstraLive.OddWaveReduction
import AstraLive.HPositiveEnergy

/-! A punctured positive germ suffices for both leading tests. The
scalar constant term is identified as a limit of the actual resolvent. -/
noncomputable section
namespace YoungRuns
open Filter Set Topology Polynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {embed : V →ₗ[ℂ] Lattice} {K : ℝ → V → Lattice}
namespace WaveData
variable {D : WaveData V}

structure Positive (D : WaveData V) (embed : V →ₗ[ℂ] Lattice)
    (K : ℝ → V → Lattice) : Prop where
  paired : ∀ x y, SingleExpansion (fun s => flipTest (embed x) (K s y))
    (fun i => D.P i x y) (fun i => D.Q i x y)
  product : ∀ y, SingleExpansion (fun s => localKernelH s (K s y))
    (fun i => embed (D.A i y)) (fun i => embed (D.B i y))

theorem Positive.approximation (h : D.Positive embed K) (r : D.RankOne) :
    D.normalized.Approximation embed (latticeTest embed) localKernelH (fun s y => K s (D.preimage y)) := by
  refine ⟨fun x y => (h.paired x (D.preimage y)).scalar, ?_⟩
  intro y n
  apply (h.product (D.preimage y) (n+1)).congr
  intro s
  rw [Finset.sum_range_succ', norm_sub_rev]
  simp only [Correction.vectorTrunc, normalized, r.right, r.b_low 0 _ (by decide), map_zero,
    smul_zero, add_zero, pow_zero, one_smul]
  rw [add_comm]


theorem Positive.constant (h : D.Positive embed K) (r : D.RankOne) (x y : V) :
    Tendsto (fun s => flipTest (embed x) (localInverseH s (embed y))) (𝓝[>] (0:ℝ))
      (𝓝 (D.P 0 x (D.preimage y))) := by
  have ha := (h.approximation r).estimates H_resolvent_growth H_local_inverse
  have ht := ha.expansion x y 0
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, div_one,
    Correction.poly_zero, normalized, logLine, r.q_low 0 x _ (by decide), C_0,
    mul_zero, add_zero, eval_C] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using! ht.norm)

end WaveData

private theorem margin_ne {f : ℝ → ℂ} {r c : ℝ} {z : ℂ}
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 z))
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f s‖ ≤ r) (h : r < c) :
    (c : ℂ) - z ≠ 0 := by
  have hn := le_of_tendsto hf.norm hb
  intro he
  rw [← sub_eq_zero.mp he,Complex.norm_real,Real.norm_eq_abs] at hn
  exact (not_le_of_gt h) ((le_abs_self _).trans hn)

theorem conjecture1b_of_positive_data {D : WaveData V} (r : D.RankOne)
    (h : D.Positive embed K) (c : HCorner D embed) : Conjecture1b := by
  obtain ⟨b,he,hb⟩ := c.tail
  have hm := HGap.margins b he hb
  have ho := h.constant r D.o D.e
  rw [c.mass_eq] at ho
  refine conjecture1b_of_lattice_approximation (h.approximation r)
    (r.leading ?_ ?_) c.mass_eq
  · rw [c.origin]
    exact margin_ne ho (hm.mono fun _ h => h.1) (by linarith [corner_bounds_H.1.1])
  · rw [c.pairing]
    exact margin_ne (h.constant r D.e D.e) (hm.mono fun _ h => h.2)
      (by linarith [corner_bounds_H.2.1.1])

end YoungRuns
