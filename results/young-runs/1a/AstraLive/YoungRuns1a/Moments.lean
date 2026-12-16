import AstraLive.YoungRuns1a.WeightedInverse
import Mathlib.Analysis.PSeries

namespace YoungRuns1a
noncomputable section

theorem summable_radius : Summable (fun x : Point => 1 / (radius x)^4) := by
  let f : ℤ → ℝ := fun n => 1 / (1 + ‖n‖)^2
  have hn : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, add_comm] using hn
  have h₀ : 0 ≤ f := fun n => by simp only [f, Pi.zero_apply]; positivity
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hf.mul_of_nonneg hf h₀ h₀)
  intro x
  unfold f radius
  rw [div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show 4 = 2 + 2 by rfl, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x.2]) _)
    (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x.1]) _)
    (by positivity) (by positivity)

theorem summable_of_decay {f : Point → ℝ} {C : ℝ} (h : ∀ d, 0 ≤ f d)
    (hc : ∀ d, radius d ^ 4 * f d ≤ C) : Summable f := by
  refine Summable.of_nonneg_of_le h ?_ (summable_radius.mul_left C)
  intro d
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (radius_pos _) _), mul_comm]
  exact hc d

theorem localized_of_decay {A : Operator}
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ x d, radius d^n * ‖entry A x (x+d)‖ ≤ C) :
    Localized A := by
  intro n
  obtain ⟨C,hc⟩ := h (4+n)
  refine ⟨_, summable_radius.mul_left C, fun x d => ?_⟩
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (radius_pos _) _), mul_comm _ (radius d^4),
    ← mul_assoc, ← pow_add]
  exact hc x d

theorem rapid_pointwise {u : Lattice} (h : Rapid u) (m : ℕ) :
    ∃ C : ℝ, ∀ x, radius x^m * ‖u.val x‖ ≤ C := by
  obtain ⟨C,hc⟩ := h m
  refine ⟨C, fun x => ?_⟩
  obtain ⟨R,hr⟩ := exists_nat_gt (radius x)
  have he := (lp.norm_apply_le_norm (by norm_num) _ x).trans (hc R)
  rw [weight_pow, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (cap_nonneg _ _), cap, min_eq_left hr.le] at he
  exact he

theorem rapid_moments {u : Lattice} (h : Rapid u) (m : ℕ) :
    Summable (fun x => radius x ^ m * ‖u.val x‖) := by
  obtain ⟨C,hc⟩ := rapid_pointwise h (4+m)
  apply summable_of_decay (C := C) (fun d => mul_nonneg (pow_nonneg (radius_pos _).le _)
    (norm_nonneg _))
  intro x
  rw [← mul_assoc, ← pow_add]
  exact hc x

theorem rapid_of_moments {u : Lattice}
    (h : ∀ m : ℕ, Summable (fun x => radius x^m * ‖u.val x‖)) : Rapid u := by
  intro m
  refine ⟨∑' x, radius x ^ m * ‖u.val x‖, fun R => ?_⟩
  apply (lp.hasSum_single (by norm_num) ((weight R ^ m) u)).norm_le_of_bounded (h m).hasSum
  intro x
  rw [lp.norm_single (by norm_num), weight_pow, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (cap_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (cap_nonneg _ _) (min_le_left _ _) m) (norm_nonneg _)

theorem mass_rapid : Rapid mass := by
  apply rapid_of_moments
  intro m
  apply summable_of_ne_finset_zero (s := {0})
  intro x hx
  simp only [Finset.mem_singleton] at hx
  simp [mass, lp.single_apply, hx]

end
end YoungRuns1a
