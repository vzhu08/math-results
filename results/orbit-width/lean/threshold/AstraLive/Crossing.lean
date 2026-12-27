import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic

theorem OrbitWidth.crossing
    (L a : ℕ) (ha : 0 < a) (h s : ℕ → ℕ)
    (hpos : ∀ i, i < L → 0 < h i)
    (haDiv : ∀ i, i < L → h i ∣ a)
    (hsDiv : ∀ i, i < L → h i ∣ s i)
    (start : a ≤ s 0) (finish : s L = 0)
    (down : ∀ i, i < L → s i ≤ s (i+1) + 1) :
    (∑ j ∈ Finset.range a, 1 / (Nat.gcd (j+1) a : ℝ)) +
      ((L : ℝ) - a) / (a : ℝ) ≤
        ∑ i ∈ Finset.range L, 1 / (h i : ℝ) := by
  -- Find the predecessor of a downward crossing of each level j+1.
  have hcross (j : ℕ) (hj : j < a) : ∃ i, i < L ∧ s i = j+1 := by
    have aux : ∀ k ≤ L, s k ≤ j → ∃ i, i < L ∧ s i = j+1 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk hs
        by_cases hle : s k ≤ j
        · exact ih (by omega) hle
        · have := down k (by omega)
          exact ⟨k, by omega, by omega⟩
    exact aux L le_rfl (by omega)
  let f (j : ℕ) := if hj : j < a then Classical.choose (hcross j hj) else 0
  have hf (j : ℕ) (hj : j ∈ Finset.range a) : f j < L ∧ s (f j) = j+1 := by
    have hj' := Finset.mem_range.mp hj
    simp only [f, dite_eq_left hj']
    exact Classical.choose_spec (hcross j hj')
  have hinj : Set.InjOn f ↑(Finset.range a) := by
    intro j hj k hk he
    have hj' := (hf j hj).2
    rw [he, (hf k hk).2] at hj'
    omega
  have hsub : (Finset.range a).image f ⊆ Finset.range L := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hf j hj).1
  -- Charge only the excess over the uniform baseline.
  let q (i : ℕ) := 1 / (h i : ℝ) - 1 / (a : ℝ)
  have hq (i : ℕ) (hi : i < L) : 0 ≤ q i :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (hpos i hi))
      (Nat.cast_le.mpr (Nat.le_of_dvd ha (haDiv i hi))))
  have htotal : ∑ j ∈ Finset.range a, (1 / (Nat.gcd (j+1) a : ℝ) - 1 / (a : ℝ)) ≤
      ∑ i ∈ Finset.range L, q i := by
    calc
      _ ≤ ∑ j ∈ Finset.range a, q (f j) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hi, he⟩ := hf j hj
        have hd := hsDiv (f j) hi
        rw [he] at hd
        have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (j+1) ha)
          (Nat.dvd_gcd hd (haDiv _ hi))
        exact sub_le_sub (div_le_div_of_nonneg_left zero_le_one
          (Nat.cast_pos.mpr (hpos _ hi)) (Nat.cast_le.mpr hle)) le_rfl
      _ = ∑ i ∈ (Finset.range a).image f, q i := (Finset.sum_image hinj).symm
      _ ≤ ∑ i ∈ Finset.range L, q i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i hi _ => hq i (Finset.mem_range.mp hi))
  simp only [q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one_div] at htotal
  rw [sub_div, sub_eq_add_neg, add_comm ((L : ℝ) / a), ← add_assoc, ← sub_eq_add_neg]
  exact le_sub_iff_add_le.mp htotal
