import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem DyadicRoundoff.sharp_recursion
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
    (∀ (ι : Type) [Fintype ι] (x y : Fin q → ι → ℝ) (j : Fin q),
      (∑ t, |P j t| * size (contract (L t) x) * size (contract (R t) y)) ≤
      g * Real.sqrt (∑ i, ∑ s, x i s ^ 2) * Real.sqrt (∑ i, ∑ s, y i s ^ 2)) →
    (∃ (a b : Fin q → ℝ) (j : Fin q), size a = 1 ∧ size b = 1 ∧
      (∑ t, |P j t| * |∑ i, L t i * a i| * |∑ i, R t i * b i|) = g) →
    (∀ c path x y, T c 0 path x y = size x * size y) →
    (∀ c k path x y,
      T c (k + 1) path x y = c * size x * size y +
        ∑ t, |P (path 0) t| * T c k (fun i => path i.succ)
          (contract (L t) (split x)) (contract (R t) (split y))) →
    (∀ (c : ℝ), 0 ≤ c → ∀ k path x y,
      T c k path x y ≤ (g ^ k + c * ∑ i ∈ Finset.range k, g ^ i) * size x * size y) ∧
    (∀ k, ∃ path x y, size x = 1 ∧ size y = 1 ∧ T 0 k path x y = g ^ k) := by
  intro size contract split step witness base recT
  have splitSize {k : ℕ} (x : (Fin (k+1) → Fin q) → ℝ) :
      Real.sqrt (∑ i, ∑ s, split x i s ^ 2) = size x := by
    have he := Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => Fin q))
      (fun v => x v ^ 2)
    rw [Fintype.sum_prod_type] at he
    exact congrArg Real.sqrt he
  constructor
  · intro c hc
    let C (k : ℕ) := g ^ k + c * ∑ i ∈ Finset.range k, g ^ i
    have hg0 : 0 ≤ g := zero_le_one.trans hg
    have pos (k : ℕ) : 0 ≤ C k := by
      unfold C
      exact add_nonneg (pow_nonneg hg0 _) (mul_nonneg hc
        (Finset.sum_nonneg fun i _ => pow_nonneg hg0 _))
    have nextC (k : ℕ) : C (k+1) = c + C k * g := by
      unfold C
      rw [Finset.sum_range_succ', pow_zero, pow_succ]
      simp only [pow_succ, ← Finset.sum_mul]
      ring
    intro k
    induction k with
    | zero => intro path x y; simp [base]
    | succ k ih =>
      intro path x y
      have h := step _ (split x) (split y) (path 0)
      rw [splitSize, splitSize] at h
      change T c (k+1) path x y ≤ C (k+1) * size x * size y
      rw [recT, nextC]
      refine le_trans ?_ (show c * size x * size y + C k * (g * size x * size y) ≤ _
        from le_of_eq (by ring))
      apply add_le_add_right
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pos k))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      refine le_trans (mul_le_mul_of_nonneg_left (ih _ _ _) (abs_nonneg _)) ?_
      change |P _ _| * (C k * _ * _) ≤ _
      exact le_of_eq (by ring)
  · obtain ⟨a, b, j, ha, hb, hj⟩ := witness
    let tensor {k : ℕ} (v : Fin q → ℝ) (x : (Fin k → Fin q) → ℝ)
        (s : Fin (k+1) → Fin q) := v (s 0) * x (fun i => s i.succ)
    have unit {k : ℕ} (v : Fin q → ℝ) (x : (Fin k → Fin q) → ℝ)
        (hv : size v = 1) (hx : size x = 1) : size (tensor v x) = 1 := by
      rw [← splitSize]
      have h : (∑ i, ∑ s, split (tensor v x) i s ^ 2) =
          (∑ i, v i ^ 2) * (∑ s, x s ^ 2) := by
        rw [Finset.sum_mul]
        simp [split, tensor, mul_pow, Finset.mul_sum]
      rw [h, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      change size v * size x = 1
      rw [hv, hx, mul_one]
    have reduce {k : ℕ} (l v : Fin q → ℝ) (x : (Fin k → Fin q) → ℝ) (u : ℝ) :
        contract l (split (fun s => u * tensor v x s)) =
        fun s => (u * ∑ i, l i * v i) * x s := by
      funext s
      simp only [contract, split, tensor, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have attain (k : ℕ) : ∃ path x y, size x = 1 ∧ size y = 1 ∧
        ∀ u v : ℝ, T 0 k path (fun s => u * x s) (fun s => v * y s) = |u| * |v| * g ^ k := by
      induction k with
      | zero =>
        refine ⟨fun _ => j, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
        · simp [size]
        · simp [size]
        · intro u v
          rw [base]
          simp [size, Real.sqrt_sq_eq_abs]
      | succ k ih =>
        obtain ⟨path, x, y, hx, hy, hxy⟩ := ih
        refine ⟨Fin.cons j path, tensor a x, tensor b y, unit _ _ ha hx, unit _ _ hb hy, ?_⟩
        intro u v
        rw [recT]
        simp only [zero_mul, zero_add, Fin.cons_zero, Fin.cons_succ, reduce, hxy, abs_mul]
        calc
          _ = (∑ t, |P j t| * |∑ i, L t i * a i| * |∑ i, R t i * b i|) *
                (|u| * |v| * g ^ k) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro t _
            ring
          _ = _ := by rw [hj, pow_succ]; ring
    intro k
    obtain ⟨path, x, y, hx, hy, hxy⟩ := attain k
    exact ⟨path, x, y, hx, hy, by simpa using hxy 1 1⟩
