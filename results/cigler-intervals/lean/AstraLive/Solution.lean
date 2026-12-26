import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 2200000
open Finset

theorem Cigler.interval_walks (c : ℕ → ℚ) :
    (∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ j * ((2 * n + 1 - j).choose j : ℚ) * c j) =
      if n = 0 then 1 else 0) ↔
    (∀ n : ℕ, ((n + 1).factorial : ℚ) * c n =
      ((Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun i => if i = 1 then 1 else 0)
        (fun r w i => ∑ j ∈ Finset.range (r + 2),
          min i j * (r + 2 - max i j) * w j) n 1 : ℕ) : ℚ)) := by
  let W : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun i => if i = 1 then 1 else 0)
    (fun r w i => ∑ j ∈ range (r + 2), min i j * (r + 2 - max i j) * w j)
  let K (n i j : ℕ) : ℚ := (min i j : ℕ) * ((n + 2 - max i j : ℕ) : ℚ)
  have diffK (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ n + 1) :
      2 * K n (k+1) j - K n k j - K n (k+2) j =
        if k+1 = j then (↑n + 2 : ℚ) else 0 := by
    rcases lt_trichotomy j (k+1) with h | h | h
    · have a : j ≤ k := by omega
      have b : j ≤ k+1 := by omega
      have e : j ≤ k+2 := by omega
      simp only [K, min_eq_right a, min_eq_right b, min_eq_right e,
        max_eq_left a, max_eq_left b, max_eq_left e, if_neg (by omega : k+1 ≠ j),
        Nat.cast_sub (show k ≤ n+2 by omega), Nat.cast_sub (show k+1 ≤ n+2 by omega),
        Nat.cast_sub (show k+2 ≤ n+2 by omega)]
      push_cast
      ring
    · subst j
      simp only [K, min_self, max_self, min_eq_left (show k ≤ k+1 by omega),
        min_eq_right (show k+1 ≤ k+2 by omega), max_eq_right (show k ≤ k+1 by omega),
        max_eq_left (show k+1 ≤ k+2 by omega), if_pos rfl,
        Nat.cast_sub (show k+1 ≤ n+2 by omega), Nat.cast_sub (show k+2 ≤ n+2 by omega)]
      push_cast
      ring
    · have a : k ≤ j := by omega
      have b : k+1 ≤ j := by omega
      have e : k+2 ≤ j := by omega
      simp only [K, min_eq_left a, min_eq_left b, min_eq_left e,
        max_eq_right a, max_eq_right b, max_eq_right e, if_neg (by omega : k+1 ≠ j)]
      push_cast
      ring
  let V (n i : ℕ) : ℚ := Nat.cast (W n i)
  have step (n i : ℕ) : V (n+1) i =
      ∑ j ∈ range (n+2), K n i j * V n j := by
    change Nat.cast (R := ℚ) (∑ j ∈ range (n+2), min i j * (n+2 - max i j) * W n j) = _
    simp only [Nat.cast_sum, Nat.cast_mul, K, V]
  have diffW (n k : ℕ) (hk : k ≤ n) :
      2 * V (n+1) (k+1) - V (n+1) k - V (n+1) (k+2) =
        (↑n + 2) * V n (k+1) := by
    rw [step, step, step, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    calc
      _ = ∑ j ∈ range (n+2), if k+1 = j then (↑n + 2 : ℚ) * V n j else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [← mul_assoc, ← sub_mul, ← sub_mul, diffK n k j hk
          (by have := mem_range.mp hj; omega), ite_mul, zero_mul]
      _ = _ := by rw [sum_ite_eq, if_pos (mem_range.mpr (by omega))]
  have wLeft (n : ℕ) : V n 0 = 0 := by
    cases n with
    | zero => change (↑(0 : ℕ) : ℚ) = 0; simp
    | succ n => rw [step]; simp [K]
  have wRight (n : ℕ) : V (n+1) (n+2) = 0 := by
    rw [step]
    apply sum_eq_zero
    intro j _
    simp [K, Nat.sub_eq_zero_of_le (le_max_left (n+2) j)]
  let F (n : ℕ) : ℚ := Nat.cast (n+1).factorial
  let Y (n k : ℕ) := (-1 : ℚ)^n * V n k / F n
  let d (n : ℕ) := V n 1 / F n
  let B (a : ℕ → ℚ) (n : ℕ) :=
    ∑ j ∈ range (n+1), (-1 : ℚ)^j * ((2*n+1-j).choose j : ℚ) * a j
  change (∀ n, B c n = if n = 0 then 1 else 0) ↔ (∀ n, F n * c n = V n 1)
  have hf (n : ℕ) : F n ≠ 0 := by
    dsimp [F]
    exact_mod_cast Nat.factorial_ne_zero (n+1)
  have fs (n : ℕ) : F (n+1) = (↑n + 2) * F n := by
    dsimp [F]
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have d0 : d 0 = 1 := by
    change (↑(1 : ℕ) : ℚ) / F 0 = 1
    simp [F]
  have diffY (n k : ℕ) (hk : k ≤ n) :
      Y (n+1) (k+2) - 2 * Y (n+1) (k+1) + Y (n+1) k = Y n (k+1) := by
    calc
      _ = (-1 : ℚ)^n * (2 * V (n+1) (k+1) - V (n+1) k - V (n+1) (k+2)) /
          F (n+1) := by dsimp [Y]; rw [pow_succ]; ring
      _ = _ := by
        rw [diffW n k hk, fs, mul_left_comm]
        exact mul_div_mul_left _ _ (by positivity : (↑n + 2 : ℚ) ≠ 0)
  let C (k l : ℕ) : ℚ := Nat.cast ((k+l).choose (2*l+1))
  have pascal (x z : ℕ) :
      ((x+2).choose (z+2) : ℚ) - 2 * ((x+1).choose (z+2) : ℚ) +
        (x.choose (z+2) : ℚ) = (x.choose z : ℚ) := by
    rw [Nat.choose_succ_succ (x+1) (z+1), Nat.choose_succ_succ x (z+1),
      Nat.choose_succ_succ x z]
    push_cast
    ring
  have diffC (k l : ℕ) :
      C (k+2) (l+1) - 2 * C (k+1) (l+1) + C k (l+1) = C (k+1) l := by
    dsimp [C]
    rw [show k+2+(l+1) = k+1+l+2 by omega, show k+1+(l+1) = k+1+l+1 by omega,
        show k+(l+1) = k+1+l by omega, show 2*(l+1)+1 = 2*l+1+2 by omega]
    exact pascal (k+1+l) (2*l+1)
  let S (n k : ℕ) := ∑ j ∈ range (n+1), C k (n-j) * ((-1 : ℚ)^j * d j)
  have cZero (k : ℕ) : C k 0 = k := by simp [C]
  have diffS (n k : ℕ) :
      S (n+1) (k+2) - 2 * S (n+1) (k+1) + S (n+1) k = S n (k+1) := by
    dsimp only [S]
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ]
    have endTerm : C (k+2) 0 * ((-1 : ℚ)^(n+1) * d (n+1)) -
        2 * (C (k+1) 0 * ((-1 : ℚ)^(n+1) * d (n+1))) +
        C k 0 * ((-1 : ℚ)^(n+1) * d (n+1)) = 0 := by
      rw [cZero, cZero, cZero]
      push_cast
      ring
    rw [Nat.sub_self, endTerm, add_zero]
    apply sum_congr rfl
    intro j hj
    have h : n+1-j = n-j+1 := by have := mem_range.mp hj; omega
    rw [h, ← mul_assoc (2 : ℚ), ← sub_mul, ← add_mul, diffC]
  have sZero (n : ℕ) : S n 0 = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [C, Nat.choose_eq_zero_of_lt (by omega : n-j < 2*(n-j)+1)]
  have sOne (n : ℕ) : S n 1 = (-1 : ℚ)^n * d n := by
    dsimp only [S]
    rw [sum_range_succ]
    have h : (∑ j ∈ range n, C 1 (n-j) * ((-1 : ℚ)^j * d j)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := mem_range.mp hj
      simp [C, Nat.choose_eq_zero_of_lt (by omega : 1+(n-j) < 2*(n-j)+1)]
    rw [h, zero_add, Nat.sub_self, cZero, Nat.cast_one, one_mul]
  clear diffK step diffW fs pascal diffC cZero
  have s0 (n : ℕ) : S n 0 = Y n 0 := by
    rw [sZero]
    simp [Y, wLeft]
  have s1 (n : ℕ) : S n 1 = Y n 1 := by
    rw [sOne]
    dsimp only [Y, d]
    ring
  have rows (n : ℕ) : ∀ k, k ≤ n+1 → S n k = Y n k := by
    induction n with
    | zero =>
      intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact s0 0
      · exact s1 0
    | succ n ih =>
      intro k
      induction k using Nat.strong_induction_on with
      | ind k prev =>
        intro hk
        rcases k with _ | (_ | j)
        · exact s0 _
        · exact s1 _
        · have a := prev j (by omega) (by omega)
          have b := prev (j+1) (by omega) (by omega)
          have e := ih (j+1) (by omega)
          linarith only [a, b, e, diffS n j, diffY n j (by omega)]
  have right (n : ℕ) : S n (n+1) = B d n := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have eq : C (n+1) (n-j) = ((2*n+1-j).choose j : ℚ) := by
      dsimp [C]
      rw [show n+1+(n-j) = 2*n+1-j by omega,
        show 2*(n-j)+1 = 2*n+1-j-j by omega, Nat.choose_symm (by omega : j ≤ 2*n+1-j)]
    rw [eq]
    ring
  have bd (n : ℕ) : B d n = if n = 0 then 1 else 0 := by
    cases n with
    | zero => simp [B, d0]
    | succ n =>
      rw [← right, rows _ _ (le_refl _)]
      simp [Y, wRight]
  have uniq (h : ∀ n, B c n = if n = 0 then 1 else 0) : c = d := by
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have eq : B c n = B d n := (h n).trans (bd n).symm
      dsimp only [B] at eq
      rw [sum_range_succ, sum_range_succ] at eq
      have prev :
          (∑ j ∈ range n, (-1 : ℚ)^j * ((2*n+1-j).choose j : ℚ) * c j) =
          ∑ j ∈ range n, (-1 : ℚ)^j * ((2*n+1-j).choose j : ℚ) * d j := by
        apply sum_congr rfl
        intro j hj
        rw [ih j (mem_range.mp hj)]
      rw [prev] at eq
      have hn : ((2*n+1-n).choose n : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2*n+1-n)).ne'
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0)) hn)
        (add_left_cancel eq)
  constructor
  · intro h n
    rw [uniq h, mul_comm]
    exact (eq_div_iff (hf n)).mp rfl
  · intro h
    have cd : c = d := by
      funext n
      exact (eq_div_iff (hf n)).mpr ((mul_comm _ _).trans (h n))
    rw [cd]
    exact bd
