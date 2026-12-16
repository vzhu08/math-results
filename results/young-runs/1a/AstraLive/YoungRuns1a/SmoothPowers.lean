import AstraLive.YoungRuns1a.ProductBounds
import AstraLive.YoungRuns1a.Projected
import AstraLive.YoungRuns1a.Moments

namespace YoungRuns1a
open scoped ContDiff
noncomputable section

def size (p : Cell) : ℝ := 1 + p.1 + p.2

theorem radius_lift (p : Cell) : radius (liftCell p) = size p := by
  simp [liftCell, radius, size]

variable {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

def AllMoments (v : Cell → V) := ∀ k : ℕ, Summable (fun p => size p ^ k * ‖v p‖)

theorem rapid_restrict {u : Lattice} (h : Rapid u) :
    AllMoments (fun p => u.val (liftCell p)) := by
  intro k
  simpa only [Function.comp_def, radius_lift] using (rapid_moments h k).comp_injective lift_injective

structure UnitField (f : D → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  norm : ∀ x, ‖f x‖ ≤ 1

def evalPowers (f g : D → ℂ) (v : Cell → V) (x : D) :=
  ∑' p : Cell, (f x ^ p.1 * g x ^ p.2) • v p

variable {f g : D → ℂ} {v : Cell → V}

theorem smooth_powers [CompleteSpace V] (hf : UnitField f) (hg : UnitField g)
    (hv : AllMoments v) : ContDiff ℝ ∞ (evalPowers f g v) := by
  choose C hC using JetBound.exists_of_compact hf.smooth hf.compact hf.norm
  choose D hD using JetBound.exists_of_compact hg.smooth hg.compact hg.norm
  let b (k : ℕ) (p : Cell) := (C k + D k)^k * (size p ^ k * ‖v p‖)
  refine contDiff_tsum (v := b)
    (f := fun p : Cell => fun x => (f x ^ p.1 * g x ^ p.2) • v p)
    (fun p => ((hf.smooth.pow _).mul (hg.smooth.pow _)).smul contDiff_const)
    (fun k _ => (hv k).mul_left _) ?_
  intro k p x _
  have hc := (hC k).nonneg
  have hd := (hD k).nonneg
  have he : p.1 * C k + p.2 * D k ≤ (C k + D k) * size p := by
    unfold size
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.2) hc,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p.1) hd]
  have ht := (((hC k).pow p.1).mul ((hD k).pow p.2)).scale (v p) x
  refine ht.trans ?_
  unfold b
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k) (norm_nonneg _)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem sum_powers [CompleteSpace V] (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hv : AllMoments v) (x : D) :
    HasSum (fun p : Cell => (f x ^ p.1 * g x ^ p.2) • v p) (evalPowers f g v x) := by
  have h : Summable (fun p => ‖v p‖) := by simpa using hv 0
  apply Summable.hasSum
  refine h.of_norm_bounded (fun p => ?_)
  rw [norm_smul, norm_mul, norm_pow, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left
    (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hf _))).trans
    (pow_le_one₀ (norm_nonneg _) (hg _)))

end
end YoungRuns1a
