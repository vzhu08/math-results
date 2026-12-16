import AstraLive.LogSeries
import Mathlib.Tactic.Ring

namespace LogObstruction

variable {𝕜 V : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

private theorem above_line (X : Expansion 𝕜 V) (n : ℕ) :
    ∀ j, n < X.d * j → ∀ x y, X.R n j x y = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j low x y
    cases j with
    | zero => simp at low
    | succ j =>
      rw [Nat.mul_succ] at low
      have hA : (∑ i ∈ Finset.range n, X.R (n-(i+1)) (j+1) x (X.A (i+1) y)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have h := Finset.mem_range.mp hi
        exact ih _ (by omega) _ (by rw [Nat.mul_succ]; omega) _ _
      have hB : (∑ i ∈ Finset.range n, X.R (n-(i+1)) j x (X.B (i+1) y)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have h := Finset.mem_range.mp hi
        by_cases h' : i+1 < X.d
        · rw [X.b_low _ _ h', map_zero]
        exact ih _ (by omega) _ (by omega) _ _
      have hK : X.K n (j+1) x y = 0 := by
        by_cases hj : j = 0
        · subst j
          apply X.k_low
          simpa using low
        exact X.k_many _ _ _ _ (by omega)
      have eq := X.identity n (j+1) x y
      simpa only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
        hA, hB, hK, add_zero] using eq

private theorem leading (X : Expansion 𝕜 V) (m : ℕ) (x y : V) :
    X.R (X.d*(m+1)) (m+1) x y + X.v y * X.R (X.d*m) m x X.e =
      X.K (X.d*(m+1)) (m+1) x y := by
  let n := X.d*(m+1)
  have hd := X.hd
  have hn : n = X.d*m + X.d := Nat.mul_succ _ _
  have hA : (∑ i ∈ Finset.range n, X.R (n-(i+1)) (m+1) x (X.A (i+1) y)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have h := Finset.mem_range.mp hi
    exact above_line X _ _ (by change n-(i+1) < n; omega) _ _
  have hB : (∑ i ∈ Finset.range n, X.R (n-(i+1)) m x (X.B (i+1) y)) =
      X.v y * X.R (X.d*m) m x X.e := by
    rw [Finset.sum_eq_single (X.d-1)]
    · rw [Nat.sub_add_cancel hd, hn, Nat.add_sub_cancel, X.b_first, map_smul, smul_eq_mul]
    · intro i hi hne
      have h := Finset.mem_range.mp hi
      by_cases h' : i+1 < X.d
      · rw [X.b_low _ _ h', map_zero]
      exact above_line X _ _ (by omega) _ _
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  have eq := X.identity n (m+1) x y
  simpa only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hA, hB, add_zero] using eq

private theorem first_log (X : Expansion 𝕜 V) (x y : V) :
    X.R X.d 1 x y = (X.h x - X.R 0 0 x X.e) * X.v y := by
  have eq := leading X 0 x y
  simp only [mul_one, mul_zero, zero_add, X.k_first] at eq
  rw [eq_sub_iff_add_eq.mpr eq]
  ring

private theorem visible (X : Expansion 𝕜 V) (x : V)
    (hx : X.h x - X.R 0 0 x X.e ≠ 0) : X.v x ≠ 0 := by
  obtain ⟨y, hy⟩ := X.detected
  have eq := X.symm x y
  rw [first_log, first_log] at eq
  intro hzero
  rw [hzero, mul_zero] at eq
  exact mul_ne_zero hx hy eq

private theorem diagonal (X : Expansion 𝕜 V) (k : ℕ) :
    ∀ y, X.v y ≠ 0 → X.R (X.d*(k+1)) (k+1) X.o y ≠ 0 := by
  induction k with
  | zero =>
    intro y hy
    simp only [zero_add, mul_one, first_log]
    exact mul_ne_zero X.at_origin hy
  | succ k ih =>
    intro y hy hz
    have eq := leading X (k+1) X.o y
    rw [X.k_many _ _ _ _ (by omega), hz, zero_add] at eq
    exact mul_ne_zero hy (ih X.e (visible X X.e X.coupling)) eq

theorem exact_log_degrees (X : Expansion 𝕜 V) :
    (∀ n j, n < X.d * j → scalar X n j = 0) ∧
    (∀ m : ℕ, 0 < m → scalar X (X.d * m) m ≠ 0) := by
  refine ⟨fun n j h => above_line X n j h _ _, ?_⟩
  rintro (_|m) h
  · omega
  exact diagonal X m X.o (visible X X.o X.at_origin)

end LogObstruction
