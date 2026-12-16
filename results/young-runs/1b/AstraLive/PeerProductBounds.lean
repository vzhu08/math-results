import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace YoungRuns1a
open scoped ContDiff
noncomputable section

variable {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

structure JetBound (k : ℕ) (c : ℝ) (f : D → V) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg : 0 ≤ c
  bound : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ c^i

variable {k : ℕ} {f g : D → ℂ} {c d : ℝ}

theorem JetBound.exists_of_compact (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hu : ∀ x, ‖f x‖ ≤ 1) (k : ℕ) : ∃ c, JetBound k c f := by
  induction k with
  | zero =>
    refine ⟨1,h,zero_le_one,fun i hi x => ?_⟩
    rw [show i = 0 by omega, norm_iteratedFDeriv_zero, pow_zero]
    exact hu _
  | succ k ih =>
    obtain ⟨c,hc'⟩ := ih
    obtain ⟨a,ha⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) (k+1)).exists_bound_of_continuous
      (h.continuous_iteratedFDeriv (by simp))
    refine ⟨max c (max 1 a),h,le_max_of_le_left hc'.nonneg,fun i hi x => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · exact ((ha x).trans (le_max_of_le_right (le_max_right _ _))).trans
        (le_self_pow₀ (le_max_of_le_right (le_max_left _ _)) (by omega))
    · exact (hc'.bound i (by omega) x).trans
        (pow_le_pow_left₀ hc'.nonneg (le_max_left _ _) _)

theorem JetBound.mul (hf : JetBound k c f) (hg : JetBound k d g) :
    JetBound k (c+d) (fun x => f x * g x) := by
  refine ⟨hf.smooth.mul hg.smooth, add_nonneg hf.nonneg hg.nonneg,fun i hi x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (by simp : (i:ℕ∞ω) ≤ ∞)).trans ?_
  rw [add_pow]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound j (by omega) x) (Nat.cast_nonneg _))
    (hg.bound (i-j) (by omega) x) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf.nonneg _))).trans_eq (by ring)

theorem JetBound.pow (hf : JetBound k c f) (n : ℕ) :
    JetBound k (n*c) (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    refine ⟨contDiff_const,le_rfl,fun i _ x => ?_⟩
    by_cases h : i = 0
    · rw [h,norm_iteratedFDeriv_zero,norm_one,pow_zero]
    · rw [iteratedFDeriv_const_of_ne h]; simp
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul hf

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

theorem JetBound.scale (hf : JetBound k c f) (v : V) (x : D) :
    ‖iteratedFDeriv ℝ k (fun y => f y • v) x‖ ≤ c^k * ‖v‖ := by
  refine (norm_iteratedFDeriv_smul_le hf.smooth (contDiff_const (c := v))
    x (by simp : (k:ℕ∞ω) ≤ ∞)).trans ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self, norm_iteratedFDeriv_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mul_le_mul_of_nonneg_right (hf.bound k le_rfl x) (norm_nonneg _)
  · intro i hi hn
    have := Finset.mem_range.mp hi
    rw [iteratedFDeriv_const_of_ne (show k-i ≠ 0 by omega)]
    simp

end
end YoungRuns1a
