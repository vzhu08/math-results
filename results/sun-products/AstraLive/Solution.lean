import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import AstraLive.Model

namespace AdjProducts

private def weight (p z : ℤ) : ℤ :=
  6 * z ^ 2 - 12 * p * z + 3 * p ^ 2

private theorem range_weight_sum (p : ℤ) (k : ℕ) :
    (((List.range k).map (fun t : ℕ => (t : ℤ) + 1)).map (weight p)).sum =
      (k : ℤ) * (((k : ℤ) + 1) * (2 * (k : ℤ) + 1 - 6 * p) + 3 * p ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Nat.cast_succ, weight]
    ring

private theorem perm_weight_sum (n : ℕ) (hn : 2 ≤ n)
    {xs : List ℤ} (hx : List.Perm xs (interior n)) (p : ℤ) :
    (xs.map (weight p)).sum =
      ((n : ℤ) - 1) * ((n : ℤ) * (2 * (n : ℤ) - 1 - 6 * p) + 3 * p ^ 2) := by
  have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [(hx.map (weight p)).sum_eq]
  unfold interior
  rw [range_weight_sum, hc]
  ring

-- Each interior vertex contributes once from each incident edge.
private theorem path_identity (w : ℤ → ℤ → ℤ) (l r : ℤ → ℤ) (k p : ℤ)
    (he : ∀ a b, 3 * w a b = k * (a * b) + l a + r b)
    (hv : ∀ z, r z + l z = weight p z)
    (a b : ℤ) (xs : List ℤ) :
    3 * pathSum w a b xs =
      k * score a b xs + l a + r b + (xs.map (weight p)).sum := by
  unfold score
  induction xs generalizing a with
  | nil =>
    simpa only [pathSum, List.map_nil, List.sum_nil, add_zero] using he a b
  | cons c xs ih =>
    simp only [pathSum, List.map_cons, List.sum_cons]
    rw [mul_add, he a c, ih c, ← hv c]
    ring

private def squareCost (p a b : ℤ) : ℤ :=
  (a + b - p) ^ 2

private def stepCost (a b : ℤ) : ℤ :=
  (b - a) * (b - a - 1)

private theorem square_identity (n : ℕ) (hn : 2 ≤ n)
    {xs : List ℤ} (hx : List.Perm xs (interior n)) :
    3 * pathSum (squareCost n) 0 n xs =
      6 * score 0 n xs - ((n : ℤ) ^ 3 - (n : ℤ)) := by
  have h := path_identity (squareCost n)
    (fun a => 3 * a ^ 2 - 6 * (n : ℤ) * a)
    (fun b => 3 * (b - (n : ℤ)) ^ 2)
    6 n
    (by intro a b; unfold squareCost; ring)
    (by intro z; unfold weight; ring)
    0 n xs
  rw [h, perm_weight_sum n hn hx n]
  ring

private theorem step_identity (n : ℕ) (hn : 2 ≤ n)
    {xs : List ℤ} (hx : List.Perm xs (interior n)) :
    3 * pathSum stepCost 0 n xs =
      2 * ((n : ℤ) ^ 3 - (n : ℤ)) - 6 * score 0 n xs := by
  have h := path_identity stepCost
    (fun a => 3 * a * (a + 1))
    (fun b => 3 * b * (b - 1))
    (-6) 0
    (by intro a b; unfold stepCost; ring)
    (by intro z; unfold weight; ring)
    0 n xs
  rw [h, perm_weight_sum n hn hx 0]
  ring

private theorem consecutive_nonneg (d : ℤ) : 0 ≤ d * (d - 1) := by
  by_cases h : d ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem step_nonneg (a b : ℤ) (xs : List ℤ) :
    0 ≤ pathSum stepCost a b xs := by
  induction xs generalizing a with
  | nil =>
    rw [pathSum]
    exact consecutive_nonneg (b - a)
  | cons c xs ih =>
    rw [pathSum]
    exact add_nonneg (consecutive_nonneg (c - a)) (ih c)

private theorem int_le_sq (d : ℤ) : d ≤ d ^ 2 := by
  have h := consecutive_nonneg d
  rw [mul_sub, mul_one, ← pow_two] at h
  exact sub_nonneg.mp h

private def height (p a : ℤ) : ℤ := min a (p - a)

private theorem height_step (p a b : ℤ) :
    height p a - height p b ≤ squareCost p a b := by
  have h₁ := int_le_sq (a + b - p)
  have h₂ := int_le_sq (-(a + b - p))
  rw [neg_sq] at h₂
  unfold height squareCost
  simp only [min_def]
  split_ifs <;> omega

private theorem height_path (p a b : ℤ) (xs : List ℤ) :
    height p a - height p b ≤ pathSum (squareCost p) a b xs := by
  induction xs generalizing a with
  | nil =>
    rw [pathSum]
    exact height_step p a b
  | cons c xs ih =>
    rw [pathSum]
    linarith only [height_step p a c, ih c]

-- A visit to m accounts for the height changes on both sides of m.
private theorem height_visit (p m b : ℤ) (xs : List ℤ) :
    ∀ a : ℤ, m ∈ xs →
      2 * height p m - height p a - height p b ≤
        pathSum (squareCost p) a b xs := by
  induction xs with
  | nil =>
    intro a hm
    simp at hm
  | cons c xs ih =>
    intro a hm
    have h : height p c - height p a ≤ squareCost p a c := by
      have h' := height_step p c a
      unfold squareCost at h' ⊢
      rw [add_comm c a] at h'
      exact h'
    rw [pathSum]
    rcases List.mem_cons.mp hm with he | ht
    · subst m
      linarith only [h, height_path p c b xs]
    · linarith only [h, ih c ht]

private theorem middle_bound (n : ℕ) (hn : 2 ≤ n)
    {xs : List ℤ} (hx : List.Perm xs (interior n)) :
    2 * ((n / 2 : ℕ) : ℤ) ≤ pathSum (squareCost n) 0 n xs := by
  have hm : ((n / 2 : ℕ) : ℤ) ∈ xs := by
    apply hx.mem_iff.mpr
    unfold interior
    refine List.mem_map.mpr ⟨n / 2 - 1, ?_, ?_⟩
    · apply List.mem_range.mpr
      omega
    · omega
  have h0 : height n 0 = 0 := by
    unfold height
    apply min_eq_left
    omega
  have hend : height n n = 0 := by
    unfold height
    rw [sub_self]
    apply min_eq_right
    omega
  have hmid : height n ((n / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) := by
    unfold height
    apply min_eq_left
    omega
  have h := height_visit n ((n / 2 : ℕ) : ℤ) n xs 0 hm
  simpa only [hmid, h0, hend, sub_zero] using h

theorem score_bounds (n : ℕ) (hn : 2 ≤ n) (xs : List ℤ)
    (hx : List.Perm xs (interior n)) :
    (n : ℤ) ^ 3 - (n : ℤ) + 6 * ((n / 2 : ℕ) : ℤ) ≤ 6 * score 0 n xs ∧
    3 * score 0 n xs ≤ (n : ℤ) ^ 3 - (n : ℤ) := by
  constructor
  · linarith only [square_identity n hn hx, middle_bound n hn hx]
  · linarith only [step_identity n hn hx, step_nonneg 0 n xs]

private theorem double_pow_le {i j : ℕ} (h : i < j) :
    2 * (2 : ℤ) ^ i ≤ (2 : ℤ) ^ j := by
  calc
    2 * (2 : ℤ) ^ i = (2 : ℤ) ^ (i + 1) := by rw [pow_succ, mul_comm]
    _ ≤ (2 : ℤ) ^ j :=
      pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.succ_le_of_lt h)

theorem power_unique (n : ℕ) (hn : 2 ≤ n) (xs ys : List ℤ)
    (hx : List.Perm xs (interior n)) (hy : List.Perm ys (interior n))
    (i j : ℕ) (hi : score 0 n xs = (2 : ℤ) ^ i)
    (hj : score 0 n ys = (2 : ℤ) ^ j) : i = j := by
  obtain ⟨lx, ux⟩ := score_bounds n hn xs hx
  obtain ⟨ly, uy⟩ := score_bounds n hn ys hy
  have hpos : 0 < ((n / 2 : ℕ) : ℤ) := by omega
  rw [hi] at lx ux
  rw [hj] at ly uy
  rcases lt_trichotomy i j with h | h | h
  · exfalso
    linarith only [lx, uy, hpos, double_pow_le h]
  · exact h
  · exfalso
    linarith only [ly, ux, hpos, double_pow_le h]

end AdjProducts
