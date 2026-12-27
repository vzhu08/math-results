import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators Classical

theorem OrbitWidth.clockSum
    (d L : ℕ) (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ)
    (R : ℕ → Fin d → ℝ) (label : ℕ → Fin d) (h : ℕ → ℕ)
    (ends : ∑ x, R L x = ∑ x, R 0 x)
    (drift : ∀ i, i < L → ∀ x,
      δ - (if x = label i then (d : ℝ) * δ else 0) ≤ R (i + 1) x - R i x)
    (fibers : ∀ i, i < L → ∀ y : ℝ,
      h i ∣ (Finset.univ.filter (fun x : Fin d => R i x = y)).card) :
    ∃ a : ℤ, ∀ i, i < L → (h i : ℤ) ∣ a - (i : ℤ) := by
  let a (i : ℕ) (x : Fin d) := δ - (if x = label i then (d : ℝ) * δ else 0)
  let b (i : ℕ) (x : Fin d) := R (i + 1) x - R i x
  -- The total lower bound is attained, so every coordinate bound is exact.
  have ha (i : ℕ) : ∑ x, a i x = 0 := by simp [a, Finset.sum_sub_distrib]
  have hb (i : ℕ) : ∑ x, b i x = (∑ x, R (i + 1) x) - ∑ x, R i x :=
    Finset.sum_sub_distrib _ _
  have le (i : ℕ) (hi : i ∈ Finset.range L) (x : Fin d) (_ : x ∈ Finset.univ) :
      a i x ≤ b i x := drift i (Finset.mem_range.mp hi) x
  have total : ∑ i ∈ Finset.range L, ∑ x, a i x = ∑ i ∈ Finset.range L, ∑ x, b i x := by
    simp_rw [ha, hb]
    rw [Finset.sum_range_sub (fun i => ∑ x, R i x), ends, sub_self, Finset.sum_const_zero]
  have row := (Finset.sum_eq_sum_iff_of_le
    (fun i hi => Finset.sum_le_sum (le i hi))).mp total
  have exact_drift (i : ℕ) (hi : i < L) (x : Fin d) :
      R (i + 1) x = R i x + δ - (if x = label i then (d : ℝ) * δ else 0) := by
    have hi' := Finset.mem_range.mpr hi
    have eq := (Finset.sum_eq_sum_iff_of_le (le i hi')).mp (row i hi') x (Finset.mem_univ x)
    rw [add_sub_assoc]
    exact sub_eq_iff_eq_add'.mp eq.symm

  -- After removing the uniform drift, exactly one floor drops by one.
  let f (i : ℕ) (y : ℝ) := ⌊(y / δ - (i : ℝ)) / (d : ℝ)⌋
  have shift (i : ℕ) (hi : i < L) (x : Fin d) :
      f (i + 1) (R (i + 1) x) = f i (R i x) - if x = label i then 1 else 0 := by
    have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    unfold f
    rw [exact_drift i hi x, Nat.cast_add, Nat.cast_one]
    by_cases hx : x = label i
    · rw [ite_eq_left hx, ite_eq_left hx, sub_div (R i x + δ), mul_div_cancel_right₀ _ hδ.ne',
        add_div, div_self hδ.ne', sub_right_comm, add_sub_add_right_eq_sub, sub_div,
        div_self hd', Int.floor_sub_one]
    · rw [ite_eq_right hx, ite_eq_right hx, sub_zero, sub_zero, add_div, div_self hδ.ne',
        add_sub_add_right_eq_sub]
  let S (i : ℕ) := ∑ x, f i (R i x)
  have clock (i : ℕ) (hi : i ≤ L) : S i = S 0 - (i : ℤ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : S (i + 1) = S i - 1 := by
        unfold S
        simp_rw [shift i hi, Finset.sum_sub_distrib]
        simp
      rw [step, ih (Nat.le_of_succ_le hi), Nat.cast_succ, sub_add_eq_sub_sub]

  -- On each fiber the summand is constant, with multiplicity divisible by h i.
  refine ⟨S 0, fun i hi => ?_⟩
  rw [← clock i hi.le]
  unfold S
  have hm : ∀ x ∈ Finset.univ, R i x ∈ Finset.univ.image (R i) :=
    fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to' hm (f i)]
  refine Finset.dvd_sum fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (fibers i hi y)) _
