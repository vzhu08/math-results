import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Kimberling

/-- A rational linear state evolution includes the companion representation
    of any monic integral recurrence. Use the same state space for all n. -/
theorem reconstruct
    {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (T : V →ₗ[ℚ] V) (L : V →ₗ[ℚ] ℚ) (f : ℕ → V)
    (u N : ℕ → ℤ) (t : ℝ) (a l : ℕ)
    (ht : 1 < t) (hirr : Irrational t) (hl : 0 < l)
    (step : ∀ n, f (n+1) = T (f n))
    (out : ∀ n, L (f n) = (u n : ℚ))
    (pos : ∀ n ≥ a, 0 < u n)
    (growth : ∀ n ≥ a, 2 * u n < u (n+l))
    (err : ∀ n ≥ a, (u n : ℝ) ≤ t * N n ∧ t * N n ≤ (u n : ℝ) + 1) :
    let g : ℕ → ℤ := fun n => N (a + l*n)
    (∀ n, 0 < g n) ∧ StrictMono g ∧
    (∀ n, ⌊t * g n⌋ = u (a + l*n)) ∧
    ∃ c : Fin (Module.finrank ℚ V + 1) → ℚ, (∃ i, c i ≠ 0) ∧
      ∀ n : ℕ, ∑ i, c i * (⌊t * g (n+i.val)⌋ : ℚ) = 0 := by
  let g : ℕ → ℤ := fun n => N (a + l*n)
  have ht0 : 0 < t := by linarith
  have hpos (n : ℕ) : 0 < g n := by
    have hu : (0 : ℝ) < u (a+l*n) := by exact_mod_cast pos _ (Nat.le_add_right a (l*n))
    have h := hu.trans_le (err _ (Nat.le_add_right a (l*n))).1
    by_contra hbad
    have hneg : (N (a+l*n) : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hbad : g n ≤ 0)
    exact (not_le_of_gt h) (mul_nonpos_of_nonneg_of_nonpos ht0.le hneg)
  have hfloor (n : ℕ) : ⌊t * g n⌋ = u (a+l*n) := by
    obtain ⟨lo, hi⟩ := err _ (Nat.le_add_right a (l*n))
    apply Int.floor_eq_iff.mpr
    refine ⟨lo, lt_of_le_of_ne hi ?_⟩
    simpa only [g, Int.cast_add, Int.cast_one] using
      (hirr.mul_intCast (hpos n).ne').ne_int (u (a+l*n) + 1)
  refine ⟨hpos, strictMono_nat_of_lt_succ ?_, hfloor, ?_⟩
  · intro n
    have h : ⌊t * g n⌋ < ⌊t * g (n+1)⌋ := by
      rw [hfloor, hfloor, Nat.mul_succ, ← Nat.add_assoc]
      have hp := pos _ (Nat.le_add_right a (l*n))
      have hg := growth _ (Nat.le_add_right a (l*n))
      omega
    by_contra hn
    have hle : (g (n+1) : ℝ) ≤ g n := by exact_mod_cast le_of_not_gt hn
    exact (not_le_of_gt h) (Int.floor_mono (mul_le_mul_of_nonneg_left hle ht0.le))
  · let F : Fin (Module.finrank ℚ V + 1) → V := fun i => f (a+l*i.val)
    have dep : ¬LinearIndependent ℚ F := by
      intro hind
      have hdim := hind.fintype_card_le_finrank
      rw [Fintype.card_fin] at hdim
      omega
    obtain ⟨c, hc, nz⟩ := Fintype.not_linearIndependent_iff.mp dep
    have rel (m : ℕ) : ∑ i, c i • f (a + l*i.val + m) = 0 := by
      induction m with
      | zero => simpa only [Nat.add_zero, F] using hc
      | succ m ih =>
        have hm := congrArg T ih
        simpa only [Nat.add_succ, step, map_sum, map_smul, map_zero] using hm
    refine ⟨c, nz, ?_⟩
    intro n
    have hq := congrArg L (rel (l*n))
    simp only [map_sum, map_smul, out, smul_eq_mul, map_zero] at hq
    convert hq using 1
    apply Finset.sum_congr rfl
    intro i _
    change c i * (⌊t * g (n+i.val)⌋ : ℚ) = c i * (u (a + l*i.val + l*n) : ℚ)
    rw [hfloor (n+i.val), show a + l*(n+i.val) = a + l*i.val + l*n by ring]

end Kimberling
