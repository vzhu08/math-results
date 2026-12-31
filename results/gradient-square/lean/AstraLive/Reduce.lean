import AstraLive.Basic

open Finset
namespace AstraLive

private theorem prefixForReduction {n : ℕ} {h : ℝ} {g A : ℕ → ℝ}
    (hg : Trace n h g A) (i : ℕ) (hi : i ≤ n) :
    A i = g i + h * ∑ l ∈ range i, g l := by
  induction i with
  | zero => simpa using hg.1
  | succ i ih =>
    rw [hg.2 i hi, ih (Nat.le_of_succ_le hi), sum_range_succ]
    ring

theorem reduceIdentity (n : ℕ) (h : ℝ) (hId : gradientIdentity n h) :
    ∃ (R : ℝ) (c : ℕ → ℝ) (w : ℕ → ℕ → ℝ), Data n h R c w := by
  obtain ⟨R, c, γ, w, hR, hc, hw, hid⟩ := hId
  have total : mass n c (fun _ => 1) = R := by
    have hz := hid 0 (fun _ => 0) (fun _ => 1)
    simp only [sub_self, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero] at hz
    rw [← sum_mul] at hz
    simp only [mass, mul_one]
    linarith only [hz]
  -- Choose f independently of x. Only the star sum and the square vary with x.
  have rawEnergy (g A : ℕ → ℝ) (x a : ℝ) (hg : Trace n h g A) :
      2 * (x - a) * mass n c g +
      (-2) * (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        w i j * ((g i - g j) * (A i - a))) +
      (x - mass n γ g)^2 + 2 * R * (g n * (a - A n) + (g n)^2 / 2) = x^2 := by
    let f := fun i : ℕ => g i * (a - A i) + (g i)^2 / 2
    let X := fun i : ℕ => x - h * ∑ l ∈ range i, g l
    have posEq (i : ℕ) (hi : i ∈ range (n+1)) : X i = x - A i + g i := by
      unfold X
      rw [prefixForReduction hg i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
      ring
    have stars :
        (∑ j ∈ range (n+1), c j * (-2 * f j + 2 * g j * X j - (g j)^2)) =
          2 * (x - a) * mass n c g := by
      rw [mass, mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      rw [posEq j hj]
      dsimp only [f]
      ring
    have pairs :
        (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j *
          (2 * (f i - f j) - 2 * g j * (X i - X j) - (g i - g j)^2)) =
          (-2) * (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
            w i j * ((g i - g j) * (A i - a))) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i hi
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      rw [posEq i hi, posEq j hj]
      dsimp only [f]
      ring
    rw [← stars, ← pairs]
    exact hid x g f
  have energy (g A : ℕ → ℝ) (a : ℝ) (hg : Trace n h g A) :
      (mass n c g)^2 = R * g n * (2 * A n - g n) +
        2 * a * (mass n c g - R * g n) +
        2 * (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
          w i j * ((g i - g j) * (A i - a))) := by
    have e₀ := rawEnergy g A 0 a hg
    have e₁ := rawEnergy g A 1 a hg
    have same : mass n γ g = mass n c g := by
      linear_combination (e₀ - e₁) / 2
    rw [same] at e₀
    linear_combination e₀
  refine ⟨R, c, w, hR, hc, hw, total, ?_, ?_⟩
  · have ones : Trace n h (fun _ => 1) (fun i => 1 + h * (i : ℝ)) := by
      constructor
      · simp
      · intro i _
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    have e := energy _ _ 0 ones
    rw [total] at e
    simp only [sub_self, zero_mul, mul_zero, sum_const_zero, add_zero] at e
    apply mul_left_cancel₀ hR.ne'
    linear_combination e
  · intro g A v B a b hg hv
    have both : Trace n h (fun i => g i + v i) (fun i => A i + B i) := by
      constructor
      · exact congrArg₂ (fun x y : ℝ => x + y) hg.1 hv.1
      · intro i hi
        change A (i+1) + B (i+1) = _
        rw [hg.2 i hi, hv.2 i hi]
        ring
    have addMass : mass n c (fun i => g i + v i) = mass n c g + mass n c v := by
      simp only [mass, mul_add, sum_add_distrib]
    have addPairs :
        (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j *
          ((g i + v i - (g j + v j)) * (A i + B i - (a + b)))) =
        (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j * ((g i - g j) * (A i - a))) +
        (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j * ((v i - v j) * (B i - b))) +
        (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j *
          ((g i - g j) * (B i - b) + (v i - v j) * (A i - a))) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i _
      refine sum_congr rfl ?_
      intro j _
      ring
    have e := energy _ _ (a + b) both
    rw [addMass, addPairs] at e
    linear_combination (e - energy g A a hg - energy v B b hv) / 2

end AstraLive
