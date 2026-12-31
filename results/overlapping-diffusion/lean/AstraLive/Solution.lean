import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

theorem WeightedForm.balance
    {V : Type} [Fintype V] (w : V → V → ℝ)
    (rows : ∀ i, ∑ j, w i j = 0)
    (cols : ∀ j, ∑ i, w i j = 0)
    (u : V → ℝ) :
    -2 * (∑ i, ∑ j, w i j * u i * u j) =
      ∑ i, ∑ j, w i j * (u i - u j)^2 := by
  have rowSq : (∑ i, ∑ j, w i j * (u i) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_mul, rows i, zero_mul]
  have colSq : (∑ i, ∑ j, w i j * (u j) ^ 2) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul, cols j, zero_mul]
  have expand (i j : V) :
      w i j * (u i - u j) ^ 2 =
        -2 * (w i j * u i * u j) + w i j * (u i) ^ 2 + w i j * (u j) ^ 2 := by
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.mul_sum, rowSq, colSq, add_zero]

theorem WeightedForm.comparison
    {I : Type} [Fintype I] (m a n x y : I → ℝ) (R : ℝ)
    (hr : 0 ≤ R) (hn : ∀ i, 0 ≤ n i)
    (hm : ∀ i, 4 * n i ≤ m i) (ha : ∀ i, 16 * n i ≤ a i) :
    let P := R + ∑ i, (m i * x i ^ 2 + a i * y i ^ 2)
    let Q := ∑ i, n i * (x i + y i) ^ 2
    11 * (P + Q) ≤ 21 * (P - Q) := by
  dsimp only
  have hsum : 0 ≤ ∑ i, (5 * (m i * x i ^ 2 + a i * y i ^ 2) -
      16 * (n i * (x i + y i) ^ 2)) := by
    apply Finset.sum_nonneg
    intro i _
    have hx := mul_nonneg (sub_nonneg.mpr (hm i)) (sq_nonneg (x i))
    have hy := mul_nonneg (sub_nonneg.mpr (ha i)) (sq_nonneg (y i))
    have hxy := mul_nonneg (hn i) (sq_nonneg (x i - 4 * y i))
    calc
      0 ≤ 5 * ((m i - 4 * n i) * x i ^ 2) + 5 * ((a i - 16 * n i) * y i ^ 2) +
          4 * (n i * (x i - 4 * y i) ^ 2) := by
        exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hx)
          (mul_nonneg (by norm_num) hy)) (mul_nonneg (by norm_num) hxy)
      _ = _ := by ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  apply sub_nonneg.mp
  calc
    0 ≤ 10 * R + 2 * (5 * (∑ i, (m i * x i ^ 2 + a i * y i ^ 2)) -
        16 * (∑ i, n i * (x i + y i) ^ 2)) := by
      exact add_nonneg (mul_nonneg (by norm_num) hr) (mul_nonneg (by norm_num) hsum)
    _ = _ := by ring

theorem WeightedForm.quadraticStencil
    (p N : ℕ) (hp : 1 ≤ p) (hN : p + 2 ≤ N)
    (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 2)
    (a u : ℕ → ℝ) (ha : ∀ j, 1 ≤ j → j < N → 2 ≤ a j) (q : ℝ) :
    let F := ∑ j ∈ Finset.Ico 1 N, a j * (u j - u (j + 1)) ^ 2
    let c := (1 - e) * (2 - e) / 2
    let m := e * (2 - e)
    let d := e * (e - 1) / 2
    let G := F + c * (q - u p) ^ 2 + m * (q - u (p + 1)) ^ 2 +
      d * (q - u (p + 2)) ^ 2
    let A := F + |c| * (q - u p) ^ 2 + |m| * (q - u (p + 1)) ^ 2 +
      |d| * (q - u (p + 2)) ^ 2
    11 * A ≤ 21 * G ∧ G ≤ A ∧ 0 ≤ G ∧
      (G = 0 ↔ ∀ j, 1 ≤ j → j ≤ N → u j = q) := by
  intro F c m d G A
  have hp1 : 1 ≤ p + 1 := hp.trans (Nat.le_succ p)
  have hp2 : 1 ≤ p + 2 := hp1.trans (Nat.le_succ (p + 1))
  have hp1N : p + 1 ≤ N := (Nat.le_succ (p + 1)).trans hN
  have hpN : p ≤ N := (Nat.le_succ p).trans hp1N
  have hterm : ∀ j ∈ Finset.Ico 1 N, 0 ≤ a j * (u j - u (j + 1)) ^ 2 := by
    intro j hj
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hj
    exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) (ha j hl hr)) (sq_nonneg _)
  have hF : 0 ≤ F := Finset.sum_nonneg hterm
  have hinterval (j : ℕ) (hl : 1 ≤ j) (hr : j < N) :
      2 * (u j - u (j + 1)) ^ 2 ≤ F := by
    exact (mul_le_mul_of_nonneg_right (ha j hl hr) (sq_nonneg (u j - u (j + 1)))).trans
      (Finset.single_le_sum hterm (Finset.mem_Ico.mpr ⟨hl, hr⟩))
  have hFA : F ≤ A := by
    have hc := mul_nonneg (abs_nonneg c) (sq_nonneg (q - u p))
    have hm := mul_nonneg (abs_nonneg m) (sq_nonneg (q - u (p + 1)))
    have hd := mul_nonneg (abs_nonneg d) (sq_nonneg (q - u (p + 2)))
    exact le_trans (le_add_of_nonneg_right hc)
      (le_trans (le_add_of_nonneg_right hm) (le_add_of_nonneg_right hd))
  have term_le (w z : ℝ) : w * z ^ 2 ≤ |w| * z ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self w) (sq_nonneg z)
  have hGA : G ≤ A :=
    add_le_add (add_le_add (add_le_add (le_refl F) (term_le c (q - u p)))
      (term_le m (q - u (p + 1)))) (term_le d (q - u (p + 2)))
  have grouped (U b v w x y z : ℝ) (hz : z = x + y) (hw : w ≤ 0)
      (h4 : 0 ≤ v + 4 * w) (h16 : 0 ≤ 2 + 16 * w)
      (hI : 2 * y ^ 2 ≤ U) (hb : 0 ≤ b) :
      11 * (U + b + v * x ^ 2 + |w| * z ^ 2) ≤
        21 * (U + b + v * x ^ 2 + w * z ^ 2) := by
    rw [hz, abs_of_nonpos hw]
    have hx := mul_nonneg h4 (sq_nonneg x)
    have hy := mul_nonneg h16 (sq_nonneg y)
    have hr := mul_nonneg (neg_nonneg.mpr hw) (sq_nonneg (x - 4 * y))
    linarith only [hx, hy, hr, hI, hb]
  have hm : 0 ≤ m := mul_nonneg he (sub_nonneg.mpr he')
  have hlower : 11 * A ≤ 21 * G := by
    unfold A G
    rw [abs_of_nonneg hm]
    rcases le_total e 1 with hl | hr
    · have hc : 0 ≤ c := div_nonneg
        (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he')) (by norm_num)
      have hd : d ≤ 0 := by
        unfold d
        linarith only [mul_nonneg he (sub_nonneg.mpr hl)]
      have h4 : 0 ≤ m + 4 * d := by
        unfold m d
        linarith only [sq_nonneg e]
      have h16 : 0 ≤ 2 + 16 * d := by
        unfold d
        linarith only [sq_nonneg (1 - 2 * e)]
      rw [abs_of_nonneg hc]
      exact grouped F (c * (q - u p) ^ 2) m d (q - u (p + 1))
        (u (p + 1) - u (p + 2)) (q - u (p + 2)) (by ring) hd h4 h16
        (hinterval (p + 1) hp1 hN) (mul_nonneg hc (sq_nonneg _))
    · have hd : 0 ≤ d := div_nonneg
        (mul_nonneg he (sub_nonneg.mpr hr)) (by norm_num)
      have hc : c ≤ 0 := by
        unfold c
        linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr he')]
      have h4 : 0 ≤ m + 4 * c := by
        unfold m c
        linarith only [sq_nonneg (2 - e)]
      have h16 : 0 ≤ 2 + 16 * c := by
        unfold c
        linarith only [sq_nonneg (3 - 2 * e)]
      have hI : 2 * (u (p + 1) - u p) ^ 2 ≤ F := by
        rw [show (u (p + 1) - u p) ^ 2 = (u p - u (p + 1)) ^ 2 by ring]
        exact hinterval p hp hp1N
      have reorder (B C D : ℝ) : F + B + C + D = F + D + C + B := by ac_rfl
      rw [abs_of_nonneg hd, reorder (|c| * (q - u p) ^ 2), reorder (c * (q - u p) ^ 2)]
      exact grouped F (d * (q - u (p + 2)) ^ 2) m c (q - u (p + 1))
        (u (p + 1) - u p) (q - u p) (by ring) hc h4 h16 hI
        (mul_nonneg hd (sq_nonneg _))
  have hcompare (X Y Z : ℝ) (hX : 0 ≤ X) (hXY : X ≤ Y) (hYZ : 11 * Y ≤ 21 * Z) :
      0 ≤ Z ∧ (Z = 0 → X = 0) := by
    constructor
    · linarith only [hX, hXY, hYZ]
    · intro hZ
      linarith only [hX, hXY, hYZ, hZ]
  obtain ⟨hG, hzero⟩ := hcompare F A G hF hFA hlower
  refine ⟨hlower, hGA, hG, ?_, ?_⟩
  · intro hz
    have hF0 := hzero hz
    have adjacent (j : ℕ) (hl : 1 ≤ j) (hr : j < N) : u j = u (j + 1) := by
      have h := hinterval j hl hr
      rw [hF0] at h
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      exact le_antisymm (by linarith only [h]) (sq_nonneg _)
    have hconst : ∀ j, 1 ≤ j → j ≤ N → u j = u 1 := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro hj hjN
        by_cases hj0 : j = 0
        · subst j
          rfl
        · have hj1 : 1 ≤ j := by omega
          exact (adjacent j hj1 hjN).symm.trans (ih hj1 ((Nat.le_succ j).trans hjN))
    have sum_weights : c + m + d = 1 := by
      unfold c m d
      ring
    unfold G at hz
    rw [hF0, hconst p hp hpN, hconst (p + 1) hp1 hp1N,
      hconst (p + 2) hp2 hN, zero_add, ← add_mul, ← add_mul, sum_weights, one_mul] at hz
    have hq : q = u 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    intro j hl hr
    exact (hconst j hl hr).trans hq.symm
  · intro hu
    have hF0 : F = 0 := by
      unfold F
      apply Finset.sum_eq_zero
      intro j hj
      obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hj
      rw [hu j hl (Nat.le_of_lt hr), hu (j + 1) (hl.trans (Nat.le_succ j)) hr]
      simp
    unfold G
    rw [hF0, hu p hp hpN, hu (p + 1) hp1 hp1N,
      hu (p + 2) hp2 hN]
    simp
