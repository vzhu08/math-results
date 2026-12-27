import AstraLive.Sharp

theorem DyadicRoundoff.weighted_recursion
    (q m : ℕ) (L R : Fin m → Fin q → ℝ) (P : Fin q → Fin m → ℝ)
    (g : ℝ) (hg : 1 ≤ g)
    (T : ℝ → (k : ℕ) → (Fin k → Fin q) →
      ((Fin k → Fin q) → ℝ) → ((Fin k → Fin q) → ℝ) → ℝ) :
    let size := fun {ι : Type} [Fintype ι] (x : ι → ℝ) =>
      Real.sqrt (∑ i, x i ^ 2)
    let contract := fun {ι : Type} (a : Fin q → ℝ) (x : Fin q → ι → ℝ) (s : ι) =>
      ∑ i, a i * x i s
    let split := fun {k : ℕ} (x : (Fin (k + 1) → Fin q) → ℝ)
      (i : Fin q) (s : Fin k → Fin q) => x (Fin.cons i s)
    (∀ j : Fin q, ∃ d : Fin m → ℝ, (∀ t, 0 < d t) ∧
      (∀ a : Fin q → ℝ, (∑ t, |P j t| * d t * (∑ i, L t i * a i)^2)
          ≤ g^2 * ∑ i, a i^2) ∧
      (∀ b : Fin q → ℝ, (∑ t, |P j t| / d t * (∑ i, R t i * b i)^2)
          ≤ ∑ i, b i^2)) →
    (∃ (a b : Fin q → ℝ) (j : Fin q) (s : Fin m → ℝ),
      size a = 1 ∧ size b = 1 ∧ (∀ t, |s t| ≤ 1) ∧
      g ≤ ∑ t, |P j t| * s t * (∑ i, L t i * a i) * (∑ i, R t i * b i)) →
    (∀ c path x y, T c 0 path x y = size x * size y) →
    (∀ c k path x y,
      T c (k + 1) path x y = c * size x * size y +
        ∑ t, |P (path 0) t| * T c k (fun i => path i.succ)
          (contract (L t) (split x)) (contract (R t) (split y))) →
    (∀ (c : ℝ), 0 ≤ c → ∀ k path x y,
      T c k path x y ≤ (g ^ k + c * ∑ i ∈ Finset.range k, g ^ i) * size x * size y) ∧
    (∀ k, ∃ path x y, size x = 1 ∧ size y = 1 ∧ T 0 k path x y = g ^ k) := by
  intro size contract split quad lower base recT
  have hstep (ι : Type) [Fintype ι] (x y : Fin q → ι → ℝ) (j : Fin q) :
      (∑ t, |P j t| * size (contract (L t) x) * size (contract (R t) y)) ≤
      g * Real.sqrt (∑ i, ∑ s, x i s ^ 2) * Real.sqrt (∑ i, ∑ s, y i s ^ 2) := by
    obtain ⟨d, hd, ha, hb⟩ := quad j
    let A := fun t => |P j t| * d t * ∑ s, contract (L t) x s ^ 2
    let B := fun t => |P j t| / d t * ∑ s, contract (R t) y s ^ 2
    have ap (t) : 0 ≤ |P j t| * d t := mul_nonneg (abs_nonneg _) (hd t).le
    have bp (t) : 0 ≤ |P j t| / d t := div_nonneg (abs_nonneg _) (hd t).le
    have nonA (t) : 0 ≤ A t := mul_nonneg (ap t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have nonB (t) : 0 ≤ B t := mul_nonneg (bp t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hA : (∑ t, A t) ≤ g ^ 2 * ∑ i, ∑ s, x i s ^ 2 := by
      unfold A
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin q))]
      apply Finset.sum_le_sum
      intro s _
      simpa only [Finset.mul_sum] using ha (fun i => x i s)
    have hB : (∑ t, B t) ≤ ∑ i, ∑ s, y i s ^ 2 := by
      unfold B
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin q))]
      exact Finset.sum_le_sum fun s _ => hb (fun i => y i s)
    have hC := (Real.sum_sqrt_mul_sqrt_le Finset.univ nonA nonB).trans
      (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq (zero_le_one.trans hg)] at hC
    refine le_trans (le_of_eq ?_) hC
    apply Finset.sum_congr rfl
    intro t _
    have hd' := hd t
    have he : Real.sqrt (|P j t| * d t) * Real.sqrt (|P j t| / d t) = |P j t| := by
      rw [← Real.sqrt_mul (ap t)]
      have he' : |P j t| * d t * (|P j t| / d t) = |P j t| ^ 2 := by
        rw [mul_assoc, mul_div_cancel₀ _ hd'.ne', sq]
      rw [he', Real.sqrt_sq (abs_nonneg _)]
    unfold A B size
    rw [Real.sqrt_mul (ap t), Real.sqrt_mul (bp t)]
    conv_lhs => rw [← he]
    ring
  refine DyadicRoundoff.sharp_recursion q m L R P g hg T hstep ?_ base recT
  obtain ⟨a, b, j, s, ha, hb, hs, hl⟩ := lower
  refine ⟨a, b, j, ha, hb, le_antisymm ?_ ?_⟩
  · have hu := hstep Unit (fun i _ => a i) (fun i _ => b i) j
    unfold size at ha hb
    simpa [size, contract, Real.sqrt_sq_eq_abs, ha, hb] using hu
  · refine hl.trans (Finset.sum_le_sum ?_)
    intro t _
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hs t)) (abs_nonneg _))
      (abs_nonneg _)
