import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Chihara.recurrence_gap
    (N : ℕ) (b : ℕ → ℕ) (hb : Monotone b) (hb0 : b 0 = 0)
    (w t C : ℕ → ℝ)
    (hw : ∀ k < N, (∑ m ∈ Ico (b k) (b (k+1)), |w m|) ≤ ((1/2 : ℝ)^k)^2)
    (ht : ∀ k < N, ((1/2 : ℝ)^k)^2 * (∑ i ∈ Ico (b k) (b (k+1)), (t i)^2) ≤ C k) :
    (∀ x : ℕ → ℝ,
      |∑ m ∈ range (b N), w m * (∑ i ∈ range (m+1), t i * x i)^2| ≤
        4 * ∑ k ∈ range N, C k * (∑ i ∈ Ico (b k) (b (k+1)), (x i)^2)) ∧
    ((∀ k < N, C k ≤ 144) → ∀ (s d : ℕ → ℝ),
      s 0 = 0 → (∀ i, s (i+1) ≠ 0) → (∀ i, d (i+1) ≠ 0) →
      (∀ i : ℕ, d (i+1) * (s i + s (i+2)) = ((i : ℝ) + 1) * s (i+1)) →
      (∀ i, d (i+1) * t i ^ 2 = s (i+1)^2) →
      (∀ i, w i * (s (i+1) * s (i+2)) = 1) →
      ∀ (z : ℝ) (p : ℕ → ℝ), p 0 = 1 → p 1 = z - 1 →
      (∀ i : ℕ, p (i+2) = (z - ((i : ℝ) + 2)) * p (i+1) -
        d (i+1) * d (i+2) * p i) →
      |z| < 1/576 → p (b N) ≠ 0) := by
  let I (k : ℕ) := Ico (b k) (b (k+1))
  have hblocks (f : ℕ → ℝ) (k : ℕ) :
      (∑ j ∈ range k, ∑ i ∈ I j, f i) = ∑ i ∈ range (b k), f i := by
    induction k with
    | zero => simp [hb0]
    | succ k ih =>
      rw [sum_range_succ, ih]
      exact sum_range_add_sum_Ico f (hb (Nat.le_succ _))
  have hprefix (f : ℕ → ℝ) (k m : ℕ) (hm : m ∈ I k) :
      (∑ l ∈ range k, ∑ i ∈ I l, f i) + (∑ i ∈ (I k).filter (· ≤ m), f i) =
        ∑ i ∈ range (m+1), f i := by
    obtain ⟨hm₁, hm₂⟩ := mem_Ico.mp hm
    have hfilter : (I k).filter (· ≤ m) = Ico (b k) (m+1) := by
      ext i
      simp only [I, mem_filter, mem_Ico]
      omega
    rw [hblocks, hfilter]
    exact sum_range_add_sum_Ico f (by omega)
  have hmain (x : ℕ → ℝ) :
      |∑ m ∈ range (b N), w m * (∑ i ∈ range (m+1), t i * x i)^2| ≤
        4 * ∑ k ∈ range N, C k * (∑ i ∈ I k, (x i)^2) := by
    rw [← hblocks (fun m => w m * (∑ i ∈ range (m+1), t i * x i)^2) N]
    have hreplace (k : ℕ) :
        (∑ m ∈ I k, w m * (∑ i ∈ range (m+1), t i * x i)^2) =
          ∑ m ∈ I k, w m * ((∑ l ∈ range k, ∑ i ∈ I l, t i * x i) +
              ∑ i ∈ (I k).filter (· ≤ m), t i * x i)^2 := by
      apply sum_congr rfl
      intro m hm
      rw [hprefix (fun i => t i * x i) k m hm]
    simp_rw [hreplace]
    let T (k : ℕ) := ∑ i ∈ I k, t i ^ 2
    let X (k : ℕ) := ∑ i ∈ I k, x i ^ 2
    let a (k : ℕ) := ((1/2 : ℝ)^k)^2
    let P (k : ℕ) := ∑ l ∈ range k, ∑ i ∈ I l, t i * x i
    let E (k : ℕ) := 4 * a k * (P k)^2
    let Q (k : ℕ) := ∑ m ∈ I k, w m * (P k + ∑ i ∈ (I k).filter (· ≤ m), t i * x i)^2
    change |∑ k ∈ range N, Q k| ≤ 4 * ∑ k ∈ range N, C k * X k
    have hsq (f : ℕ → ℝ) (s : Finset ℕ) : 0 ≤ ∑ i ∈ s, f i ^ 2 :=
      sum_nonneg (fun i _ => sq_nonneg (f i))
    have hsub (f : ℕ → ℝ) {s u : Finset ℕ} (hs : s ⊆ u) :
        (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ u, f i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (f i))
    let U (k : ℕ) := 2 * ((P k)^2 + T k * X k)
    have hU (k : ℕ) (s : Finset ℕ) (hs : s ⊆ I k) :
        (P k + ∑ i ∈ s, t i * x i)^2 ≤ U k := by
      have h : (∑ i ∈ s, t i * x i)^2 ≤ T k * X k :=
        (sum_mul_sq_le_sq_mul_sq s t x).trans
          (mul_le_mul (hsub t hs) (hsub x hs) (hsq x s) (hsq t (I k)))
      dsimp only [U]
      linarith only [h, sq_nonneg (P k - ∑ i ∈ s, t i * x i)]
    have hQ (k : ℕ) (hk : k < N) : |Q k| ≤ a k * U k := by
      have hu : 0 ≤ U k := (sq_nonneg _).trans (hU k (I k) (by exact Subset.rfl))
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw k hk) hu)
      rw [sum_mul]
      apply sum_le_sum
      intro m _
      rw [abs_mul, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (hU k _ (filter_subset _ _)) (abs_nonneg _)
    have hE (k : ℕ) : E (k+1) ≤ a k * U k := by
      have ha : 4 * a (k+1) = a k := by
        dsimp only [a]
        rw [pow_succ]
        ring
      have hp : P (k+1) = P k + ∑ i ∈ I k, t i * x i := sum_range_succ _ _
      dsimp only [E]
      rw [ha, hp]
      exact mul_le_mul_of_nonneg_left (hU k _ Subset.rfl) (sq_nonneg _)
    have hstep (k : ℕ) (hk : k ∈ range N) :
        |Q k| + (E (k+1) - E k) ≤ 4 * (C k * X k) := by
      have hk' := mem_range.mp hk
      have ht' : a k * T k ≤ C k := ht k hk'
      have hx : 0 ≤ X k := hsq x _
      have hu : 2 * (a k * U k) - E k = 4 * (a k * T k * X k) := by
        dsimp only [U, E]
        ring
      linarith only [hQ k hk', hE k, hu, mul_le_mul_of_nonneg_right ht' hx]
    have hsum := sum_le_sum hstep
    rw [sum_add_distrib, sum_range_sub E, ← mul_sum] at hsum
    have h0 : E 0 = 0 := by simp [E, P]
    have hN : 0 ≤ E N :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    linarith only [abs_sum_le_sum_abs Q (range N), hsum, h0, hN]
  refine ⟨hmain, ?_⟩
  intro hC s d hs0 hs hd hdiag ht2 hw2 z p hp0 hp1 hp hz hroot
  have hgap (y F : ℕ → ℝ)
      (hF₀ : F 0 = 0) (hyn : y (b N) = 0) (hne : ∃ i < b N, t i * y i ≠ 0)
      (hF : ∀ i < b N, F (i+1) - F i = z * (t i)^2 * y i)
      (hy : ∀ i < b N, y i - y (i+1) = w i * F (i+1)) :
      1/576 ≤ |z| := by
    let x (i : ℕ) := t i * y i
    let S (i : ℕ) := ∑ j ∈ range i, t j * x j
    let D := ∑ i ∈ range (b N), x i ^ 2
    let Q := ∑ i ∈ range (b N), w i * S (i+1)^2
    have hD : 0 < D := by
      obtain ⟨j, hj, hj'⟩ := hne
      exact sum_pos' (fun i _ => sq_nonneg (x i)) ⟨j, mem_range.mpr hj, sq_pos_of_ne_zero hj'⟩
    have hS (i : ℕ) : S (i+1) = S i + t i * x i := sum_range_succ _ _
    have hflux (i : ℕ) (hi : i ≤ b N) : F i = z * S i := by
      induction i with
      | zero => simp [hF₀, S]
      | succ i ih =>
        rw [hS]
        have he : F (i+1) - F i = z * t i * x i := by
          rw [hF i hi]
          dsimp only [x]
          ring
        rw [ih (by omega)] at he
        linarith only [he]
    have hid : D = z * Q := by
      have hloc (i : ℕ) (hi : i ∈ range (b N)) :
          x i ^ 2 - z * (w i * S (i+1)^2) =
            y (i+1) * S (i+1) - y i * S i := by
        have hy' := hy i (mem_range.mp hi)
        rw [hflux (i+1) (mem_range.mp hi)] at hy'
        have hx : x i = t i * y i := rfl
        linarith only [congrArg (fun u => u * S (i+1)) hy',
          congrArg (fun u => y i * u) (hS i), congrArg (fun u => u * x i) hx]
      apply sub_eq_zero.mp
      dsimp only [D, Q]
      rw [mul_sum, ← sum_sub_distrib]
      calc
        _ = ∑ i ∈ range (b N), (y (i+1) * S (i+1) - y i * S i) := sum_congr rfl hloc
        _ = y (b N) * S (b N) - y 0 * S 0 := sum_range_sub (fun j => y j * S j) (b N)
        _ = 0 := by simp [hyn, S]
    have hQ : |Q| ≤ 576 * D := by
      have hc : (∑ k ∈ range N, C k * ∑ i ∈ I k, x i ^ 2) ≤ 144 * D := by
        dsimp only [D]
        rw [← hblocks (fun i => x i ^ 2) N, mul_sum]
        apply sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (hC k (mem_range.mp hk))
          (sum_nonneg (fun i _ => sq_nonneg (x i)))
      exact (hmain x).trans (by linarith only [hc])
    have ha := congrArg abs hid
    rw [abs_of_pos hD, abs_mul] at ha
    apply le_of_mul_le_mul_right _ hD
    linarith only [ha, mul_le_mul_of_nonneg_left hQ (abs_nonneg z)]
  let q (i : ℕ) := ∏ j ∈ range i, ((-1 : ℝ) / d (j+1))
  let u (i : ℕ) := q i * p i
  let y (i : ℕ) := u i / s (i+1)
  let F (i : ℕ) := s i * s (i+1) * (y (i-1) - y i)
  have hq (i : ℕ) : d (i+1) * q (i+1) = -q i := by
    have hq' : q (i+1) = q i * ((-1 : ℝ) / d (i+1)) := prod_range_succ _ _
    rw [hq', mul_left_comm, mul_div_cancel₀ _ (hd i), mul_neg_one]
  have hy (i : ℕ) : s (i+1) * y i = u i := mul_div_cancel₀ _ (hs i)
  have hq0 : q 0 = 1 := by simp [q]
  have hu0 : u 0 = 1 := by simp [u, hq0, hp0]
  have hf0 : F 0 = 0 := by simp [F, hs0]
  have hyn : y (b N) = 0 := by simp [y, u, hroot]
  have hne : ∃ i < b N, t i * y i ≠ 0 := by
    have hn : 0 < b N := by
      by_contra! h
      rw [show b N = 0 by omega, hp0] at hroot
      exact one_ne_zero hroot
    have ht0 : t 0 ≠ 0 := by
      intro he
      have h := ht2 0
      rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
      exact pow_ne_zero 2 (hs 0) h.symm
    refine ⟨0, hn, mul_ne_zero ht0 ?_⟩
    exact div_ne_zero (by rw [hu0]; exact one_ne_zero) (hs 0)
  have hu (i : ℕ) : d (i+1) * u (i+1) = -q i * p (i+1) := by
    dsimp only [u]
    rw [← mul_assoc, hq]
  have hrec (i : ℕ) :
      d (i+1) * (u (i+1) + s i * y (i-1)) = ((i : ℝ) + 1 - z) * u i := by
    rw [mul_add, hu]
    cases i with
    | zero =>
      rw [hs0, hu0, hq0, hp1]
      norm_num
    | succ i =>
      rw [Nat.succ_sub_one, hy, hp, Nat.cast_succ]
      dsimp only [u]
      linarith only [congrArg (fun v => v * d (i+2) * p i) (hq i)]
  have hF (i : ℕ) (_ : i < b N) : F (i+1) - F i = z * t i ^ 2 * y i := by
    have hr := hrec i
    rw [← hy (i+1), ← hy i] at hr
    apply mul_left_cancel₀ (hd i)
    dsimp only [F]
    rw [Nat.add_sub_cancel]
    linarith only [congrArg (fun v => v * s (i+1)) hr,
      congrArg (fun v => v * s (i+1) * y i) (hdiag i),
      congrArg (fun v => z * v * y i) (ht2 i)]
  have hdiff (i : ℕ) (_ : i < b N) : y i - y (i+1) = w i * F (i+1) := by
    dsimp only [F]
    rw [Nat.add_sub_cancel, ← mul_assoc, hw2, one_mul]
  exact (not_le.mpr hz) (hgap y F hf0 hyn hne hF hdiff)
