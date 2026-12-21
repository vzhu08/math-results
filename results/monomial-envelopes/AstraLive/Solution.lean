import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AstraLive

set_option maxHeartbeats 1000000 in
theorem monomial_chord (n i : ℕ) (hn : 2 ≤ n) (hi : i ≤ n)
    (r : ℝ) (hr : 1 ≤ r) :
    (1 + (i : ℝ) / n * (r - 1)) ^ n - r ^ i ≤
      (1 + r ^ n) / 2 - ((1 + r) / 2) ^ n := by
  let t : ℝ := (i : ℝ) / n
  let u : ℝ := r - 1
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hnpos.le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hnpos).mpr
    rw [one_mul]
    exact_mod_cast hi
  have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hpas (a b : ℕ) :
      (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) := by
    rfl
  have hmono (a b j : ℕ) (hab : a ≤ b) : a.choose j ≤ b.choose j := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      refine ih.trans ?_
      cases j with
      | zero => simp
      | succ j =>
        rw [hpas b j]
        exact Nat.le_add_left _ _
  have hstep (k m : ℕ) (hk : 0 < k) (hm : m < n) :
      ((m + 1).choose k : ℝ) ≤
        (m.choose k : ℝ) + (n.choose k : ℝ) * k / n := by
    cases k with
    | zero => omega
    | succ j =>
      have he := Nat.add_one_mul_choose_eq (n - 1) j
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at he
      have hle : m.choose j * n ≤ n.choose (j + 1) * (j + 1) := by
        calc
          _ ≤ (n - 1).choose j * n :=
            Nat.mul_le_mul_right n (hmono m (n - 1) j (by omega))
          _ = _ := by simpa only [Nat.mul_comm] using he
      rw [hpas m j, Nat.cast_add, add_comm (m.choose j : ℝ)]
      refine add_le_add le_rfl ((le_div_iff₀ hnpos).mpr ?_)
      exact_mod_cast hle
  have hlower (k : ℕ) (hk : 0 < k) :
      (n.choose k : ℝ) * (1 - (k : ℝ) * (1 - t)) ≤ (i.choose k : ℝ) := by
    let c : ℝ := (n.choose k : ℝ) * k / n
    have haux (m : ℕ) (him : i ≤ m) :
        m ≤ n → (m.choose k : ℝ) ≤
          (i.choose k : ℝ) + ((m : ℝ) - i) * c := by
      induction m, him using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        intro hm
        have hprev := ih (by omega)
        calc
          _ ≤ (m.choose k : ℝ) + c := hstep k m hk (by omega)
          _ ≤ ((i.choose k : ℝ) + ((m : ℝ) - i) * c) + c :=
            add_le_add hprev le_rfl
          _ = _ := by push_cast; ring
    calc
      _ = (n.choose k : ℝ) - ((n : ℝ) - i) * c := by
        dsimp [c, t]
        field_simp [hnpos.ne']
      _ ≤ _ := sub_le_iff_le_add.mpr (haux n hi le_rfl)
  have hdiff (v : ℝ) (hv : 0 ≤ v) (hvt : v ≤ t) (m : ℕ) :
      t ^ m - v ^ m ≤ (m : ℝ) * (t - v) := by
    have htv : 0 ≤ t - v := sub_nonneg.mpr hvt
    induction m with
    | zero => simp
    | succ m ih =>
      have hvm : v ^ m ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hv (hvt.trans ht1) m
      calc
        t ^ (m + 1) - v ^ (m + 1) =
            (t ^ m - v ^ m) * t + v ^ m * (t - v) := by
          rw [pow_succ, pow_succ]
          ring
        _ ≤ ((m : ℝ) * (t - v)) * 1 + 1 * (t - v) :=
          add_le_add
            (mul_le_mul ih ht1 ht0 (mul_nonneg (Nat.cast_nonneg m) htv))
            (mul_le_mul_of_nonneg_right hvm htv)
        _ = ((m + 1 : ℕ) : ℝ) * (t - v) := by push_cast; ring
  have hpeak (k : ℕ) (hk : 0 < k) (hv : 0 ≤ 1 - 1 / (k : ℝ)) :
      (1 - 1 / (k : ℝ)) ^ k ≤ 1 / 2 - (1 / 2 : ℝ) ^ k := by
    by_cases h1 : k = 1
    · subst k
      norm_num
    by_cases h2 : k = 2
    · subst k
      norm_num
    have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
    have hbase : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
      rw [sub_eq_add_neg, add_comm]
      exact Real.add_one_le_exp _
    have hhalf : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc
      _ ≤ Real.exp (-(1 / (k : ℝ))) ^ k := pow_le_pow_left₀ hv hbase k
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hkp.ne']
      _ ≤ 3 / 8 := by
        rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos 1)]
        have he := Real.exp_one_gt_d9
        norm_num at he
        linarith only [he]
      _ = (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := sub_le_sub le_rfl hhalf
  have hcoef (k : ℕ) (hk : 0 < k) :
      (n.choose k : ℝ) * t ^ k - (i.choose k : ℝ) ≤
        (n.choose k : ℝ) * (1 / 2 - (1 / 2 : ℝ) ^ k) := by
    let v : ℝ := 1 - 1 / (k : ℝ)
    have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k := by
      exact_mod_cast (show 1 ≤ k by omega)
    have hv : 0 ≤ v := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hkp).mpr
      simpa only [one_mul] using hk1
    have hc : 0 ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
    have hmax : (n.choose k : ℝ) * t ^ k - (i.choose k : ℝ) ≤
        (n.choose k : ℝ) * v ^ k := by
      rcases le_total t v with h | h
      · exact (sub_le_self _ (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 h k) hc)
      · have hvk : (k : ℝ) * (t - v) = 1 - (k : ℝ) * (1 - t) := by
          dsimp [v]
          field_simp [hkp.ne']; ring
        have hd := hdiff v hv h k
        rw [hvk] at hd
        have hb := (mul_le_mul_of_nonneg_left hd hc).trans (hlower k hk)
        rw [mul_sub] at hb
        apply sub_le_iff_le_add.mpr
        rw [add_comm]
        exact sub_le_iff_le_add.mp hb
    exact hmax.trans (mul_le_mul_of_nonneg_left (hpeak k hk hv) hc)
  have hexpand (m : ℕ) (hm : m ≤ n) (x : ℝ) :
      (1 + x) ^ m =
        ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) * x ^ k := by
    calc
      _ = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k := by
        rw [add_comm (1 : ℝ) x, add_pow]
        refine Finset.sum_congr rfl ?_
        intro k _
        simp only [one_pow]; ring
      _ = _ := by
        have hs : Finset.range (m + 1) ⊆ Finset.range (n + 1) := by
          intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
        refine Finset.sum_subset hs ?_
        intro k _ hkm
        have hmk : m < k := by
          simp only [Finset.mem_range] at hkm
          omega
        simp [Nat.choose_eq_zero_of_lt hmk]
  have hsum :
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (t * u) ^ k) -
        (∑ k ∈ Finset.range (n + 1), (i.choose k : ℝ) * u ^ k) ≤
      ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (0 : ℝ) ^ k) +
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * u ^ k)) / 2 -
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((1 / 2 : ℝ) * u) ^ k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum ?_
    intro k _
    by_cases hk : k = 0
    · subst k
      norm_num [Nat.choose_zero_right]
    simp only [zero_pow hk, mul_pow]
    calc
      _ = ((n.choose k : ℝ) * t ^ k - (i.choose k : ℝ)) * u ^ k := by ring
      _ ≤ ((n.choose k : ℝ) * (1 / 2 - (1 / 2 : ℝ) ^ k)) * u ^ k :=
        mul_le_mul_of_nonneg_right (hcoef k (Nat.pos_of_ne_zero hk))
          (pow_nonneg hu k)
      _ = _ := by ring
  rw [← hexpand n le_rfl (t * u), ← hexpand i hi u,
    ← hexpand n le_rfl 0, ← hexpand n le_rfl u,
    ← hexpand n le_rfl ((1 / 2 : ℝ) * u), add_zero, one_pow] at hsum
  have hur : 1 + u = r := by dsimp [u]; ring
  have hmid : 1 + (1 / 2 : ℝ) * u = (1 + r) / 2 := by dsimp [u]; ring
  rw [hur, hmid] at hsum
  exact hsum

end AstraLive
