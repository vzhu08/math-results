import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-- Scalar certificate for the two normalized ADMM bounds, conditional on
the four-step estimate and reduced one-step and terminal inequalities.
Y, R, D and X are squared norms of y_k, r_k, d_k and x_{k+1} - x_k.
Z k pairs d_k with x_{k+1} - x_k. U and T pair y_N with r_N and d_N
with x_N respectively. J is the normalized terminal dual gap. -/
theorem AstraLive.admmEnergyBounds
    (η E J U T : ℝ) (hη : 0 ≤ η) (N : ℕ) (hN : 4 ≤ N)
    (Y R D X Z H P : ℕ → ℝ)
    (hbase : 2 * (4 + η) * D 4 ≤ E - Y 4 - 8 * P 4 - 4 * (4 + η) * R 4)
    (hd : ∀ k, 4 ≤ k → k ≤ N → 0 ≤ D k)
    (hharm : ∀ k, 4 ≤ k → k ≤ N → η * R k ≤ H k)
    (hx : ∀ k, 4 ≤ k → k < N → 0 ≤ X k)
    (hyoung : ∀ k, 4 ≤ k → k < N → 0 ≤ 4 * D k + 20 * Z k + 25 * X k)
    (hbal : ∀ k, 4 ≤ k → k < N →
      2 * P (k+1) + H (k+1) + R (k+1) ≤ Y k - Y (k+1))
    (hflow : ∀ k, 4 ≤ k → k < N →
      2 * R (k+1) + 2 * Z k + X k ≤ 2 * (P k - P (k+1)))
    (hmono : ∀ k, 4 ≤ k → k < N →
      3 * X k + 2 * Z k + D (k+1) ≤ R k - R (k+1))
    (hlower : H N - 2 * T ≤ 2 * P N)
    (hupper : 2 * P N + H N ≤ 2 * U)
    (hgap : 2 * (J - P N) ≤ D N)
    (hcross : 2 * T ≤ H N - η * R N + D N)
    (hsquare : ∀ c : ℝ, 2 * c * U ≤ Y N + c ^ 2 * R N) :
    (N : ℝ) * ((N : ℝ) + η) / 2 * D N ≤
      E - Y N - 2 * (N : ℝ) * P N - (N : ℝ) * ((N : ℝ) + η) * R N ∧
    (4 * (N : ℝ) + 2 * η) * J ≤ E ∧
    ((N : ℝ) + η) ^ 2 * R N ≤ E := by
  let W (k : ℕ) := (k : ℝ) * ((k : ℝ) + η)
  let V (k : ℕ) := E - Y k - 2 * (k : ℝ) * P k - W k * R k
  have step (k : ℕ) (hk : 4 ≤ k) (hkn : k < N)
      (ih : W k / 2 * D k ≤ V k) : W (k+1) / 2 * D (k+1) ≤ V (k+1) := by
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hj : 4 ≤ k + 1 := hk.trans (Nat.le_succ k)
    have hw : 0 ≤ W k := mul_nonneg hk0 (add_nonneg hk0 hη)
    have hw4 : 4 * ((k : ℝ) + η) ≤ W k :=
      mul_le_mul_of_nonneg_right hk4 (add_nonneg hk0 hη)
    have inc : W (k+1) = W k + 2 * (k : ℝ) + 1 + η := by
      dsimp only [W]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hnext : W (k+1) / 2 ≤ W k := by
      linarith only [inc, hw4, hk4, hη]
    have gain : (3 * W k + (k : ℝ)) * X k + 2 * (W k + (k : ℝ)) * Z k +
        W k * D (k+1) ≤ V (k+1) - V k := by
      dsimp only [V]
      rw [inc, Nat.cast_add, Nat.cast_one]
      linarith only [hbal k hk hkn, hharm (k+1) hj hkn,
        mul_le_mul_of_nonneg_left (hflow k hk hkn) hk0,
        mul_le_mul_of_nonneg_left (hmono k hk hkn) hw]
    have hdcoef : 0 ≤ W k - 4 * (k : ℝ) := by linarith only [hw4, hη]
    have hxcoef : 0 ≤ W k - 3 * (k : ℝ) := by linarith only [hw4, hη, hk0]
    have pay : 0 ≤ W k / 2 * D k + (3 * W k + (k : ℝ)) * X k +
        2 * (W k + (k : ℝ)) * Z k := by
      linarith only [mul_nonneg (add_nonneg hw hk0) (hyoung k hk hkn),
        mul_nonneg hdcoef (hd k hk (Nat.le_of_lt hkn)), mul_nonneg hxcoef (hx k hk hkn)]
    exact (mul_le_mul_of_nonneg_right hnext (hd (k+1) hj hkn)).trans
      (by linarith only [gain, pay, ih])
  have energy (m : ℕ) (hm : 4 ≤ m) (hmN : m ≤ N) : W m / 2 * D m ≤ V m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [W, V] <;> linarith only [hbase]
    | succ k hk ih => exact step k hk hmN (ih (Nat.le_of_succ_le hmN))
  have he : (N : ℝ) * ((N : ℝ) + η) / 2 * D N ≤
      E - Y N - 2 * (N : ℝ) * P N - (N : ℝ) * ((N : ℝ) + η) * R N :=
    energy N hN le_rfl
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hn4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hq := add_nonneg hn hη
  have hcost : 2 * (N : ℝ) + η ≤ (N : ℝ) * ((N : ℝ) + η) / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hn4 hq, hη]
  refine ⟨he, ?_, ?_⟩
  · have hpos : 0 ≤ 2 * (N : ℝ) + η := by linarith only [hn, hη]
    linarith only [he, mul_le_mul_of_nonneg_right hcost (hd N hN le_rfl),
      mul_le_mul_of_nonneg_left hgap hpos, mul_le_mul_of_nonneg_left hupper hq,
      mul_le_mul_of_nonneg_left (hharm N hN le_rfl) hq, hsquare ((N : ℝ) + η)]
  · have hres : (N : ℝ) + η ≤ (N : ℝ) * ((N : ℝ) + η) / 2 := by
      linarith only [hn, hcost]
    linarith only [he, mul_le_mul_of_nonneg_right hres (hd N hN le_rfl),
      mul_le_mul_of_nonneg_left hlower hq, mul_le_mul_of_nonneg_left hupper hη,
      mul_le_mul_of_nonneg_left hcross hq,
      mul_le_mul_of_nonneg_left (hharm N hN le_rfl) hη, hsquare η]
