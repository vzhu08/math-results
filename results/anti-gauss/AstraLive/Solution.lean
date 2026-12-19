import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

open Filter
open scoped BigOperators Topology

namespace JacobiAntiGauss

/-
The Jacobi endpoint formulas, the two logarithmic derivative identities,
and strict interlacing are explicit hypotheses in Data below.
The reduction of the published parameter conditions and strict tests to
these inputs and the scalar expressions below is not formalized here.
Indices start at zero, so y 0 and y 1 denote the first two Q roots.
-/

def D (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + 2)

def a (n : ℕ) : ℝ :=
  -2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))

def r (n : ℕ) : ℝ :=
  -((2 * (n : ℝ) + 1) * ((n : ℝ) + 2)) /
    (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3))

def q (n : ℕ) : ℝ := 2 * r n + a n + 1

def H (n : ℕ) : ℝ :=
  (2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1) *
    (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)

def tail (n : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, 1 / (1 + y (i + 1))

def scale (n : ℕ) (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2) / (n : ℝ)

theorem strict_test_values (n : ℕ) :
    (0 : ℝ) < 1 / 2 ∧ 0 < 4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 5 / 2 := by
  constructor <;> positivity

theorem D_succ (n : ℕ) :
    D (n + 1) = D n + (2 * (n : ℝ) + 3) := by
  unfold D
  push_cast
  ring

theorem q_eq (n : ℕ) :
    q n = -(1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
      (2 * (n : ℝ) + 3))) := by
  unfold q r a
  field_simp; ring

theorem q_neg (n : ℕ) : q n < 0 := by
  rw [q_eq]
  exact neg_neg_of_pos (by positivity)

theorem correction (n : ℕ) :
    2 * r n * (2 * (n : ℝ) + 3) + 1 = q n * H n := by
  rw [q_eq]
  unfold r H
  field_simp; ring

private theorem one_le_real {n : ℕ} (hn : 0 < n) : (1 : ℝ) ≤ n := by
  exact_mod_cast (show 1 ≤ n from hn)

private theorem real_le_sq {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hx : (0 : ℝ) ≤ n := by positivity
  simpa only [pow_two, mul_one] using
    mul_le_mul_of_nonneg_left (one_le_real hn) hx

theorem D_upper {n : ℕ} (hn : 0 < n) :
    D n ≤ 3 * (n : ℝ) ^ 2 := by
  unfold D
  nlinarith only [real_le_sq hn]

theorem H_lower (n : ℕ) : 8 * (n : ℝ) ^ 4 ≤ H n := by
  apply sub_nonneg.mp
  rw [show H n - 8 * (n : ℝ) ^ 4 =
      32 * (n : ℝ) ^ 3 + 42 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 3 by
    unfold H
    ring]
  positivity

theorem HD_upper {n : ℕ} (hn : 0 < n) :
    H n + D n ≤ 8 * (n : ℝ) ^ 4 + 100 * (n : ℝ) ^ 3 := by
  apply sub_nonneg.mp
  rw [show 8 * (n : ℝ) ^ 4 + 100 * (n : ℝ) ^ 3 - (H n + D n) =
      ((n : ℝ) - 1) * (68 * (n : ℝ) ^ 2 + 25 * (n : ℝ) + 3) by
    unfold H D
    ring]
  exact mul_nonneg (sub_nonneg.mpr (one_le_real hn)) (by positivity)

theorem q_small {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (hlarge : 1 / c < (n : ℝ)) : |q n| < c / (n : ℝ) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 1 < (n : ℝ) * c := (div_lt_iff₀ hc).mp hlarge
  have hd : (n : ℝ) ^ 2 ≤
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) := by
    apply sub_nonneg.mp
    rw [show ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
        (2 * (n : ℝ) + 3) - (n : ℝ) ^ 2 =
        4 * (n : ℝ) ^ 3 + 11 * (n : ℝ) ^ 2 + 11 * (n : ℝ) + 3 by ring]
    positivity
  rw [abs_of_neg (q_neg n), q_eq, neg_neg]
  apply (div_lt_div_iff₀ (by positivity) hx).2
  nlinarith only [mul_lt_mul_of_pos_right hb hx,
    mul_le_mul_of_nonneg_left hd hc.le]

/-
p, pNext, dp, dpNext, Q and dQ are endpoint values at -1.
The derivative fields for p and pNext use the endpoint formulas after
multiplication by their respective polynomial values.
The Q fields encode evaluation and differentiation of
Q(x) = 2 p_(n+1)(x) + (a_n - x) p_n(x).
Only x 0 through x (n-1) and y 0 through y n are used.
-/
structure Data (n : ℕ) (y : ℕ → ℝ) where
  x : ℕ → ℝ
  p : ℝ
  pNext : ℝ
  dp : ℝ
  dpNext : ℝ
  Q : ℝ
  dQ : ℝ
  p_ne : p ≠ 0
  next_eq : pNext = r n * p
  deriv_p : dp = -(D n * p)
  deriv_next : dpNext = -(D (n + 1) * pNext)
  value_Q : Q = 2 * pNext + (a n + 1) * p
  deriv_Q : dQ = 2 * dpNext + (a n + 1) * dp - p
  log_p : (∑ i ∈ Finset.range n, 1 / (1 + x i)) = -dp / p
  log_Q : 1 / (1 + y 0) + tail n y = -dQ / Q
  left : -1 < y 0
  interlace : ∀ i : ℕ, i < n → y i < x i ∧ x i < y (i + 1)
  right : y n < 1

namespace Data

variable {n : ℕ} {y : ℕ → ℝ}

theorem Q_eq (z : Data n y) : z.Q = q n * z.p := by
  rw [z.value_Q, z.next_eq]
  unfold q
  ring

theorem Q_ne (z : Data n y) : z.Q ≠ 0 := by
  rw [z.Q_eq]
  exact mul_ne_zero (q_neg n).ne z.p_ne

theorem log_Q_value (z : Data n y) : -z.dQ / z.Q = D n + H n := by
  apply (div_eq_iff z.Q_ne).2
  calc
    -z.dQ = (D n * q n +
        (2 * r n * (2 * (n : ℝ) + 3) + 1)) * z.p := by
      rw [z.deriv_Q, z.deriv_next, z.deriv_p, z.next_eq, D_succ]
      unfold q
      ring
    _ = (D n + H n) * z.Q := by
      rw [correction, z.Q_eq]
      ring

theorem x_sum (z : Data n y) :
    (∑ i ∈ Finset.range n, 1 / (1 + z.x i)) = D n := by
  rw [z.log_p, z.deriv_p, neg_neg]
  exact (div_eq_iff z.p_ne).2 rfl

theorem y0_le (z : Data n y) (i : ℕ) (hi : i ≤ n) : y 0 ≤ y i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    obtain ⟨hl, hr⟩ := z.interlace i hi
    exact (ih (Nat.le_of_succ_le hi)).trans (hl.trans hr).le

theorem y_pos (z : Data n y) (i : ℕ) (hi : i ≤ n) : 0 < 1 + y i := by
  linarith only [z.left, z.y0_le i hi]

theorem tail_le (z : Data n y) : tail n y ≤ D n := by
  rw [← z.x_sum]
  unfold tail
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  obtain ⟨hl, hr⟩ := z.interlace i hi'
  have hx : 0 < 1 + z.x i := by
    linarith only [z.y_pos i hi'.le, hl]
  exact one_div_le_one_div_of_le hx (by linarith only [hr])

theorem second_le_tail (z : Data n y) (hn : 0 < n) :
    1 / (1 + y 1) ≤ tail n y := by
  unfold tail
  have hm : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  exact Finset.single_le_sum
    (f := fun i : ℕ => 1 / (1 + y (i + 1)))
    (fun i hi => (one_div_pos.mpr
      (z.y_pos (i + 1) (Finset.mem_range.mp hi))).le) hm

theorem tail_pos (z : Data n y) (hn : 0 < n) : 0 < tail n y := by
  exact (one_div_pos.mpr (z.y_pos 1 hn)).trans_le (z.second_le_tail hn)

theorem reciprocal_bounds (z : Data n y) (hn : 0 < n) :
    H n ≤ 1 / (1 + y 0) ∧ 1 / (1 + y 0) ≤ H n + D n := by
  have hs := z.log_Q.trans z.log_Q_value
  constructor
  · linarith only [hs, z.tail_le]
  · linarith only [hs, z.tail_pos hn]

theorem endpoint_products (z : Data n y) (hn : 0 < n) :
    8 * (n : ℝ) ^ 4 * (1 + y 0) ≤ 1 ∧
    1 ≤ (8 * (n : ℝ) ^ 4 + 100 * (n : ℝ) ^ 3) * (1 + y 0) := by
  have ht := z.y_pos 0 (Nat.zero_le n)
  obtain ⟨hl, hu⟩ := z.reciprocal_bounds hn
  exact ⟨(le_div_iff₀ ht).mp ((H_lower n).trans hl),
    (div_le_iff₀ ht).mp (hu.trans (HD_upper hn))⟩

theorem first_upper (z : Data n y) (hn : 0 < n) :
    1 + y 0 ≤ 1 / (8 * (n : ℝ) ^ 4) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ (by positivity : 0 < 8 * (n : ℝ) ^ 4)).2
  rw [mul_comm]
  exact (z.endpoint_products hn).1

theorem second_lower (z : Data n y) (hn : 0 < n) :
    1 / (3 * (n : ℝ) ^ 2) ≤ 1 / D n ∧ 1 / D n ≤ 1 + y 1 := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < D n := by
    unfold D
    exact mul_pos hx (by positivity)
  have hs := (z.second_le_tail hn).trans z.tail_le
  have hp := (div_le_iff₀ (z.y_pos 1 hn)).mp hs
  constructor
  · exact one_div_le_one_div_of_le hd (D_upper hn)
  · apply (div_le_iff₀ hd).2
    rw [mul_comm (1 + y 1)]
    exact hp

theorem endpoint_error (z : Data n y) (hn : 0 < n) :
    0 ≤ 1 / 8 - (n : ℝ) ^ 4 * (1 + y 0) ∧
    1 / 8 - (n : ℝ) ^ 4 * (1 + y 0) ≤ 2 / (n : ℝ) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ha, hb⟩ := z.endpoint_products hn
  have hm := mul_le_mul_of_nonneg_left hb hx.le
  constructor
  · nlinarith only [ha]
  · apply (le_div_iff₀ hx).2
    nlinarith only [ha, hm]

theorem first_small (z : Data n y) (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (hlarge : 1 / c < (n : ℝ)) : 1 + y 0 < c / (n : ℝ) ^ 2 := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 1 < (n : ℝ) * c := (div_lt_iff₀ hc).mp hlarge
  have hle : (n : ℝ) ≤ 8 * (n : ℝ) ^ 2 := by
    linarith only [real_le_sq hn, one_le_real hn]
  have hc1 : 1 < c * (8 * (n : ℝ) ^ 2) := by
    nlinarith only [hb, mul_le_mul_of_nonneg_left hle hc.le]
  refine lt_of_le_of_lt (z.first_upper hn) ?_
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_lt_mul_of_pos_right hc1
    (show 0 < (n : ℝ) ^ 2 by positivity)]

theorem gap_lower (z : Data n y) (hn : 0 < n) :
    1 / (6 * (n : ℝ) ^ 2) ≤ y 1 - y 0 := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hx2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 :=
    (one_le_real hn).trans (real_le_sq hn)
  have hden : 6 * (n : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ 4 := by
    nlinarith only [hx2, sq_nonneg ((n : ℝ) ^ 2 - 1)]
  have hfirst : 1 + y 0 ≤ 1 / (6 * (n : ℝ) ^ 2) :=
    (z.first_upper hn).trans (one_div_le_one_div_of_le (by positivity) hden)
  obtain ⟨hlo, hhi⟩ := z.second_lower hn
  have heq : 1 / (3 * (n : ℝ) ^ 2) = 2 * (1 / (6 * (n : ℝ) ^ 2)) := by
    field_simp; ring
  linarith only [hfirst, hlo, hhi, heq]

theorem scale_pos (z : Data n y) (hn : 0 < n) : 0 < scale n (y 0) := by
  have hu : y 0 < 1 := (z.y0_le n le_rfl).trans_lt z.right
  have hs : 0 < 1 - (y 0) ^ 2 := by
    rw [show 1 - (y 0) ^ 2 = (1 + y 0) * (1 - y 0) by ring]
    exact mul_pos (z.y_pos 0 (Nat.zero_le n)) (sub_pos.mpr hu)
  unfold scale
  exact div_pos (Real.sqrt_pos.mpr hs) (by exact_mod_cast hn)

theorem scale_upper (z : Data n y) (hn : 0 < n) :
    scale n (y 0) ≤ 1 / (2 * (n : ℝ) ^ 3) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (1 - (y 0) ^ 2) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
    calc
      Real.sqrt (1 - (y 0) ^ 2) ≤
          Real.sqrt ((1 / (2 * (n : ℝ) ^ 2)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc
          1 - (y 0) ^ 2 ≤ 2 * (1 + y 0) := by
            nlinarith only [sq_nonneg (1 + y 0)]
          _ ≤ 2 * (1 / (8 * (n : ℝ) ^ 4)) := by
            exact mul_le_mul_of_nonneg_left (z.first_upper hn) (by norm_num)
          _ = (1 / (2 * (n : ℝ) ^ 2)) ^ 2 := by
            field_simp; ring
      _ = 1 / (2 * (n : ℝ) ^ 2) := Real.sqrt_sq (by positivity)
  unfold scale
  calc
    Real.sqrt (1 - (y 0) ^ 2) / (n : ℝ) ≤
        (1 / (2 * (n : ℝ) ^ 2)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hs hx.le
    _ = 1 / (2 * (n : ℝ) ^ 3) := by field_simp

theorem ratio_lower (z : Data n y) (hn : 0 < n) :
    (n : ℝ) / 3 ≤ (y 1 - y 0) / scale n (y 0) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ (z.scale_pos hn)).2
  calc
    (n : ℝ) / 3 * scale n (y 0) ≤
        (n : ℝ) / 3 * (1 / (2 * (n : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left (z.scale_upper hn) (by positivity)
    _ = 1 / (6 * (n : ℝ) ^ 2) := by field_simp; ring
    _ ≤ y 1 - y 0 := z.gap_lower hn

end Data

/- No endpoint data at n = 0 are required. -/
theorem endpoint_limit (Y : ℕ → ℕ → ℝ)
    (family : ∀ n : ℕ, 0 < n → Data n (Y n)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * (1 + Y n 0))
      atTop (𝓝 (1 / 8 : ℝ)) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N + 1, ?_⟩
  intro n hn
  have hNn : N < n := hn
  have hp : 0 < n := lt_of_le_of_lt (Nat.zero_le N) hNn
  have hx : (0 : ℝ) < n := by exact_mod_cast hp
  have hbig : (2 : ℝ) / ε < (n : ℝ) :=
    hN.trans (by exact_mod_cast hNn)
  have hsmall : (2 : ℝ) / (n : ℝ) < ε := by
    apply (div_lt_iff₀ hx).2
    linarith only [(div_lt_iff₀ hε).mp hbig]
  obtain ⟨hlo, hhi⟩ := (family n hp).endpoint_error hp
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hlo]
  exact hhi.trans_lt hsmall

/- For every proposed positive lower constant and every proposed upper
constant, a single arbitrarily large index violates all three bounds. -/
theorem counterexamples (Y : ℕ → ℕ → ℝ)
    (family : ∀ n : ℕ, 0 < n → Data n (Y n))
    (c C : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 0 < n ∧
      |q n| < c / (n : ℝ) ∧
      1 + Y n 0 < c / (n : ℝ) ^ 2 ∧
      C < (Y n 1 - Y n 0) / scale n (Y n 0) ∧
      C * scale n (Y n 0) < Y n 1 - Y n 0 := by
  obtain ⟨n, h⟩ := exists_nat_gt (max (N : ℝ) (max (1 / c) (3 * C)))
  obtain ⟨hm, hlarge⟩ := max_lt_iff.mp h
  obtain ⟨hl, hC⟩ := max_lt_iff.mp hlarge
  have hN : N < n := by exact_mod_cast hm
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le N) hN
  have z := family n hn
  have hr : C < (Y n 1 - Y n 0) / scale n (Y n 0) := by
    apply lt_of_lt_of_le _ (z.ratio_lower hn)
    linarith only [hC]
  exact ⟨n, hN, hn, q_small hn hc hl, z.first_small hn hc hl, hr,
    (lt_div_iff₀ (z.scale_pos hn)).mp hr⟩

theorem ratio_unbounded (Y : ℕ → ℕ → ℝ)
    (family : ∀ n : ℕ, 0 < n → Data n (Y n)) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ C < (Y n 1 - Y n 0) / scale n (Y n 0) := by
  obtain ⟨n, hN, _, _, _, hr, _⟩ := counterexamples Y family 1 C one_pos N
  exact ⟨n, hN, hr⟩

theorem no_uniform_endpoint_separation (Y : ℕ → ℕ → ℝ)
    (family : ∀ n : ℕ, 0 < n → Data n (Y n)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N < n →
      c / (n : ℝ) ^ 2 ≤ 1 + Y n 0 := by
  rintro ⟨c, hc, N, h⟩
  obtain ⟨n, hN, _, _, hs, _, _⟩ := counterexamples Y family c 0 hc N
  exact (not_lt_of_ge (h n hN)) hs

theorem no_uniform_gap_upper (Y : ℕ → ℕ → ℝ)
    (family : ∀ n : ℕ, 0 < n → Data n (Y n)) :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N < n →
      Y n 1 - Y n 0 ≤ C * scale n (Y n 0) := by
  rintro ⟨C, N, h⟩
  obtain ⟨n, hN, _, _, _, _, hg⟩ := counterexamples Y family 1 C one_pos N
  exact (not_lt_of_ge (h n hN)) hg

end JacobiAntiGauss
