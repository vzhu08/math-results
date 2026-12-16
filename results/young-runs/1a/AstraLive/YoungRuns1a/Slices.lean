import AstraLive.YoungRuns1a.Columns

namespace YoungRuns1a
open MeasureTheory
open scoped Classical
noncomputable section

theorem norm_sum_mul_sq {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖^2 ≤ (∑ i ∈ s, ‖a i‖^2) * ∑ i ∈ s, ‖b i‖^2 := by
  have h := norm_sum_le s (fun i => a i * b i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

def slice (k : Cell → Point) (d : Cell → ℕ) (a : ℕ → Angle → ℂ) : Columns :=
  fun p θ => a (d p) θ * mode (k p) θ

theorem synth_slice (s : Finset Cell) (k : Cell → Point) (d : Cell → ℕ)
    (a : ℕ → Angle → ℂ) (v : Cell → ℂ) (θ : Angle) :
    (∑ p ∈ s, v p * slice k d a p θ) =
    ∑ n ∈ s.image d, a n θ * synth (s.filter (fun p => d p = n)) k v θ := by
  symm
  apply Finset.sum_image'
  intro p _
  rw [synth, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [slice, (Finset.mem_filter.mp hq).2, mul_left_comm]

theorem geometric_slice {a : ℕ → Angle → ℂ} {ε : ℝ}
    (ha : ∀ n θ, ‖a n θ‖ ≤ ε * (3/4)^n) (s : Finset ℕ) (θ : Angle) :
    ∑ n ∈ s, ‖a n θ‖^2 ≤ 4*ε^2 := by
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (3/4)^2) (by norm_num)
  have he := hs.summable.sum_le_tsum s (fun _ _ => by positivity)
  rw [hs.tsum_eq] at he
  calc
    _ ≤ ∑ n ∈ s, ε^2 * ((3/4)^2)^n := Finset.sum_le_sum fun n _ => by
      rw [pow_right_comm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha _ _) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (he.trans (by norm_num)) (sq_nonneg _)

/-- A depth can be either lattice coordinate, or identically zero for
the ordinary wave. All modes keep both of their shifted exponents. -/
theorem slice_bound {k : Cell → Point} (hk : Function.Injective k)
    (d : Cell → ℕ) {a : ℕ → Angle → ℂ} {ε : ℝ}
    (ha : ∀ n θ, ‖a n θ‖ ≤ ε * (3/4)^n) :
    ColumnBound (slice k d a) (4*ε^2) := by
  intro s v
  let f (n : ℕ) (θ : Angle) := ‖synth (s.filter fun p => d p = n) k v θ‖^2
  have hf (n : ℕ) : Integrable (f n) torus := synth_integrable _ _ _
  have he : (∫ θ, 4*ε^2 * ∑ n ∈ s.image d, f n θ ∂torus) =
      4*ε^2 * ∑ p ∈ s, ‖v p‖^2 := by
    rw [integral_const_mul, integral_finsetSum _ (fun n _ => hf n)]
    simp only [f, parseval _ k hk]
    rw [Finset.sum_fiberwise_of_maps_to (g := d) (s := s) (t := s.image d)
      (fun p h => Finset.mem_image_of_mem _ h)]
  rw [← he]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ (fun n _ => hf n)).const_mul _) ?_
  apply Filter.Eventually.of_forall
  intro θ
  simp only [synth_slice]
  refine (norm_sum_mul_sq (s.image d) (fun n => a n θ)
    (fun n => synth (s.filter fun p => d p = n) k v θ)).trans ?_
  exact mul_le_mul_of_nonneg_right (geometric_slice ha _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end
end YoungRuns1a
