import AstraLive.YoungRuns1a.Euler

namespace YoungRuns1a

open scoped BigOperators Polynomial
open Polynomial

variable {K : Type*} [Field K]

private noncomputable def prefixKiller (B shift : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.range B, (X + C (shift : K) - C (j : K))

private theorem prefixKiller_ne_zero (B shift : ℕ) :
    (prefixKiller B shift : Polynomial K) ≠ 0 := by
  unfold prefixKiller
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [add_sub_assoc, ← C_sub]
  exact (monic_X_add_C _).ne_zero

private theorem eval_prefixKiller (B m shift : ℕ) (h : shift ≤ m) :
    (prefixKiller B shift : Polynomial K).eval ((m - shift : ℕ) : K) =
      ∏ j ∈ Finset.range B, ((m : K) - (j : K)) := by
  rw [prefixKiller, eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [Nat.cast_sub h]

private noncomputable def rescale (i : ℕ) : Polynomial K :=
  C ((3 : K)⁻¹) * X - C (i : K)

variable [CharZero K]

private theorem exists_eval_nat_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    ∃ n : ℕ, p.eval (n : K) ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : (Set.range (fun n : ℕ => (n : K))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  exact hinf.mono (by rintro _ ⟨n, rfl⟩; exact h n)

private theorem eval_rescale (i n : ℕ) :
    (rescale i : Polynomial K).eval (3 * ((n : K) + (i : K))) = (n : K) := by
  simp [rescale]

private theorem comp_rescale_ne_zero (p : Polynomial K) (hp : p ≠ 0) (i : ℕ) :
    p.comp (rescale i) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_eval_nat_ne_zero hp
  intro h
  apply hn
  have he := congrArg (Polynomial.eval (3 * ((n : K) + (i : K)))) h
  simpa [eval_comp, eval_rescale] using he

private theorem shiftThree_injective (d : ℕ) :
    Function.Injective (shiftThree (d := d)) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold shiftThree at h
  omega

/-- A nonzero family in this normal order gives a nonzero operator on
coefficient sequences. A single monomial detects it. -/
theorem eulerCoeff_nonzero {d : ℕ} (Q : Fin (d + 1) → Polynomial K)
    (hQ : ∃ i, Q i ≠ 0) : ∃ (f : ℕ → K) (m : ℕ), eulerCoeff Q f m ≠ 0 := by
  obtain ⟨i, hi⟩ := hQ
  obtain ⟨k, hk⟩ := exists_eval_nat_ne_zero hi
  let f (n : ℕ) : K := if n = k then 1 else 0
  let m := k + shiftThree i
  have hshift : shiftThree i ≤ m := by dsimp [m]; omega
  refine ⟨f, m, ?_⟩
  unfold eulerCoeff
  rw [Finset.sum_eq_single i]
  · simpa [hshift, m, f] using hk
  · intro j _ hji
    by_cases hj : shiftThree j ≤ m
    · have he : m - shiftThree j ≠ k := by
        intro he
        apply hji
        apply shiftThree_injective d
        dsimp [m] at hj he
        omega
      simp [hj, f, he]
    · simp [hj]
  · simp

/-- Homogenization after inserting two zero coefficients between consecutive
terms. The finite exceptional prefix is killed by a single polynomial in
the Euler operator. -/
theorem recurrence_to_eulerCoeff {a : ℕ → K} (h : EventuallyPRecursive a) :
    ∃ (d : ℕ) (Q : Fin (d + 1) → Polynomial K),
      (∃ i, Q i ≠ 0) ∧ ∀ m, eulerCoeff Q (spreadThree a) m = 0 := by
  obtain ⟨d, N, p, ⟨i, hp⟩, hrec⟩ := h
  let B := 3 * (N + d)
  let Q (i : Fin (d + 1)) : Polynomial K :=
    prefixKiller B (shiftThree i) * (p i).comp (rescale i.val)
  refine ⟨d, Q, ⟨i, mul_ne_zero (prefixKiller_ne_zero B (shiftThree i))
    (comp_rescale_ne_zero _ hp _)⟩, ?_⟩
  intro m
  unfold eulerCoeff
  by_cases hm : m < B
  · apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i hj
      have hkill : (prefixKiller B (shiftThree j) : Polynomial K).eval
          ((m - shiftThree j : ℕ) : K) = 0 := by
        rw [eval_prefixKiller _ _ _ hj]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hm) (sub_self _)
      simp [Q, hkill]
    · rfl
  · by_cases hdiv : 3 ∣ m
    · obtain ⟨k, rfl⟩ := hdiv
      have hk : N + d ≤ k := by dsimp [B] at hm; omega
      let c : K := ∏ j ∈ Finset.range B, (((3 * k : ℕ) : K) - (j : K))
      calc
        _ = ∑ j : Fin (d + 1), c * ((p j).eval ((k - d : ℕ) : K) *
            a (k - d + j.val)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hs : shiftThree j ≤ 3 * k := by unfold shiftThree; omega
          have hj : j.val ≤ d := by have := j.isLt; omega
          rw [ite_eq_left hs]
          have hdegree : 3 * k - shiftThree j = 3 * (k - d + j.val) := by
            unfold shiftThree; omega
          rw [show (Q j).eval ((3 * k - shiftThree j : ℕ) : K) =
              c * (p j).eval ((k - d : ℕ) : K) by
            dsimp [Q, c]
            rw [eval_mul, eval_prefixKiller _ _ _ hs, eval_comp, hdegree]
            simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, eval_rescale]]
          simp [hdegree, spreadThree, mul_assoc]
        _ = 0 := by rw [← Finset.mul_sum, hrec (k - d) (by omega), mul_zero]
    · apply Finset.sum_eq_zero
      intro j _
      split
      · rename_i hj
        have hd : ¬ 3 ∣ m - shiftThree j := by
          rintro ⟨k, hk⟩
          exact hdiv ⟨k + (d - j.val), by unfold shiftThree at hk hj; omega⟩
        simp [spreadThree, hd]
      · rfl

open PowerSeries in
theorem coeff_euler (f : PowerSeries K) (n : ℕ) :
    coeff n (euler f) = (n : K) * coeff n f := by
  cases n with
  | zero =>
    rw [euler, ← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow']
    simp
  | succ n =>
    rw [euler, ← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_derivative]
    simp [Nat.cast_succ, mul_comm]

open PowerSeries in
private theorem coeff_iterate_euler (f : PowerSeries K) (n k : ℕ) :
    coeff n (euler^[k] f) = (n : K)^k * coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ']
    exact (mul_assoc ..).symm

open PowerSeries in
theorem coeff_eulerPolynomial (P : Polynomial K) (f : PowerSeries K) (n : ℕ) :
    coeff n (eulerPolynomial P f) = P.eval (n : K) * coeff n f := by
  simp only [eulerPolynomial, map_sum, coeff_smul, coeff_iterate_euler, smul_eq_mul,
    Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, mul_assoc]

open PowerSeries in
/-- An eventual recurrence gives a homogeneous formal differential equation for
`∑ a(n)t^(3n)`. The polynomial family is nonzero and the shifts are distinct. -/
theorem recurrence_to_eulerEquation {a : ℕ → K} (h : EventuallyPRecursive a) :
    ∃ (d : ℕ) (Q : Fin (d + 1) → Polynomial K), (∃ i, Q i ≠ 0) ∧
      (∑ i, eulerPolynomial (Q i) (PowerSeries.mk (spreadThree a)) *
        PowerSeries.X ^ shiftThree i) = 0 := by
  obtain ⟨d, Q, hQ, heq⟩ := recurrence_to_eulerCoeff h
  refine ⟨d, Q, hQ, PowerSeries.ext (fun m => ?_)⟩
  simpa only [map_sum, map_zero, PowerSeries.coeff_mul_X_pow', coeff_eulerPolynomial, coeff_mk,
    eulerCoeff] using heq m

end YoungRuns1a
