import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Basic.Real.Basic

theorem OrbitWidth.carry
    (m L : ℕ) (hm : 0 < m) (h q z : ℕ → ℕ)
    (start : z 0 = 0) (finish : z L = m)
    (divm : ∀ i, i < L → h i ∣ m)
    (pos : ∀ i, i < L → 0 < h i)
    (endpoint : ∀ i, i < L → z i < z (i+1) → h i ∣ z (i+1))
    (length : ∀ i, i < L → z (i+1) ≤ z i + 1 + q i) :
    (∑ j ∈ Finset.range m, 1 / (Nat.gcd (j+1) m : ℝ)) ≤
      ∑ i ∈ Finset.range L, (1 / (h i : ℝ) + (q i : ℝ)) := by
  let f (j : ℕ) := 1 / (Nat.gcd (j+1) m : ℝ)
  let U (n : ℕ) := ∑ j ∈ Finset.range n, f j
  have hf (j : ℕ) : 0 ≤ f j := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have step (j : ℕ) : U (j+1) = U j + f j := Finset.sum_range_succ _ _
  have mono : Monotone U := monotone_nat_of_le_succ fun j => by
    rw [step]
    exact le_add_of_nonneg_right (hf j)
  have bound (k r : ℕ) : U (k+r) ≤ U k + r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc,step,Nat.cast_succ,← add_assoc]
      have hp := Nat.gcd_pos_of_pos_right (k+r+1) hm
      have h1 : (1 : ℝ) ≤ Nat.gcd (k+r+1) m := by exact_mod_cast (show 1 ≤ Nat.gcd (k+r+1) m from hp)
      exact add_le_add ih ((div_le_iff₀ (zero_lt_one.trans_le h1)).mpr (by simpa using h1))
  have cost (i : ℕ) (hi : i < L) :
      U (z (i+1)) ≤ U (z i) + (1 / (h i : ℝ) + (q i : ℝ)) := by
    by_cases hlt : z i < z (i+1)
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z (i+1) ≠ 0)
      have hd := endpoint i hi hlt
      rw [hj] at hd ⊢
      have hl := length i hi
      have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (j+1) hm) (Nat.dvd_gcd hd (divm i hi))
      have hcost : f j ≤ 1 / (h i : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (pos i hi)) (Nat.cast_le.mpr hle)
      rw [step,add_comm (1 / _),← add_assoc]
      exact add_le_add ((mono (show j ≤ z i + q i by omega)).trans (bound _ _)) hcost
    · exact (mono (le_of_not_gt hlt)).trans (le_add_of_nonneg_right
        (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have total (n : ℕ) (hn : n ≤ L) :
      U (z n) ≤ ∑ i ∈ Finset.range n, (1 / (h i : ℝ) + (q i : ℝ)) := by
    induction n with
    | zero => simp [start,U]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (cost n hn).trans (add_le_add (ih (by omega)) le_rfl)
  have last := total L le_rfl
  rw [finish] at last
  exact last
