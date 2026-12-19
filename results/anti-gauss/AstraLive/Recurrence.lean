import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
noncomputable section

namespace JacobiRecurrence
def u (k : ℕ) : ℝ :=
  2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) /
    ((2 * (k : ℝ) + 1) * ((k : ℝ) + 2))
def v (k : ℕ) : ℝ :=
  (k : ℝ) * (2 * (k : ℝ) + 3) ^ 2 /
    (((k : ℝ) + 2) * (2 * (k : ℝ) + 1) ^ 2)
def state : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 0)
  | k + 1, t =>
    let z := state k t
    let d := u k * t * z.1 + v k * z.2
    (z.1 - d, d)
def S (k : ℕ) (t : ℝ) : ℝ := (state k t).1
def «delta» (k : ℕ) (t : ℝ) : ℝ := (state k t).2
def R (n : ℕ) : ℝ := 1 / u n
def W (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)
def Q (n : ℕ) (t : ℝ) : ℝ :=
  2 * R n * «delta» (n + 1) t - (1 / W n + t) * S n t

theorem S_zero (t : ℝ) : S 0 t = 1 := rfl

theorem delta_zero (t : ℝ) : «delta» 0 t = 0 := rfl

theorem S_succ (k : ℕ) (t : ℝ) :
    S (k + 1) t = S k t - «delta» (k + 1) t := rfl

theorem delta_succ (k : ℕ) (t : ℝ) :
    «delta» (k + 1) t = u k * t * S k t + v k * «delta» k t := rfl

theorem u_pos (k : ℕ) : 0 < u k := by
  unfold u
  positivity

theorem v_nonneg (k : ℕ) : 0 ≤ v k := by
  unfold v
  positivity

theorem coeff_identity (k : ℕ) :
    u k + v k * (2 * (k : ℝ) + 1) = 2 * (k : ℝ) + 3 := by
  have h₁ : 0 < 2 * (k : ℝ) + 1 := by positivity
  have h₂ : 0 < (k : ℝ) + 2 := by positivity
  unfold u v
  field_simp [h₁.ne', h₂.ne']; ring

private def totalCoeff (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 2)

private def stepCoeff (k : ℕ) : ℝ :=
  2 * (k : ℝ) + 3

private theorem totalCoeff_nonneg (k : ℕ) : 0 ≤ totalCoeff k := by
  unfold totalCoeff
  positivity

private theorem stepCoeff_pos (k : ℕ) : 0 < stepCoeff k := by
  unfold stepCoeff
  positivity

private theorem totalCoeff_succ (k : ℕ) :
    totalCoeff (k + 1) = totalCoeff k + stepCoeff k := by
  unfold totalCoeff stepCoeff
  push_cast
  ring

private theorem coeff_succ (k : ℕ) :
    u (k + 1) + v (k + 1) * stepCoeff k = stepCoeff (k + 1) := by
  have h : 2 * ((k + 1 : ℕ) : ℝ) + 1 = stepCoeff k := by
    unfold stepCoeff
    push_cast
    ring
  have he := coeff_identity (k + 1)
  rw [h] at he
  exact he

private theorem prev_small (k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (h : totalCoeff (k + 1) * t ≤ 1 / 2) :
    totalCoeff k * t ≤ 1 / 2 := by
  rw [totalCoeff_succ, add_mul] at h
  exact (le_add_of_nonneg_right (mul_nonneg (stepCoeff_pos k).le ht)).trans h

private theorem estimates (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (h : totalCoeff n * t ≤ 1 / 2) :
    1 - totalCoeff n * t ≤ S n t ∧ S n t ≤ 1 ∧
    stepCoeff n * t / 2 ≤ «delta» (n + 1) t ∧
    «delta» (n + 1) t ≤ stepCoeff n * t := by
  induction n with
  | zero =>
    rw [delta_succ 0 t, S_zero, delta_zero]
    norm_num [totalCoeff, stepCoeff, u, v]; linarith
  | succ k ih =>
    obtain ⟨hl, hr, hd, he⟩ := ih (prev_small k t ht h)
    have hd0 : 0 ≤ «delta» (k + 1) t :=
      (div_nonneg (mul_nonneg (stepCoeff_pos k).le ht)
        (by norm_num : (0 : ℝ) ≤ 2)).trans hd
    have hl' : 1 - totalCoeff (k + 1) * t ≤ S (k + 1) t := by
      rw [S_succ, totalCoeff_succ, add_mul]
      linarith only [hl, he]
    have hr' : S (k + 1) t ≤ 1 := by
      rw [S_succ]
      exact (sub_le_self _ hd0).trans hr
    have hs : 1 / 2 ≤ S (k + 1) t := by
      linarith only [hl', h]
    have hu := mul_nonneg (u_pos (k + 1)).le ht
    have hv := v_nonneg (k + 1)
    refine ⟨hl', hr', ?_⟩
    rw [delta_succ (k + 1) t, ← coeff_succ k]
    constructor
    · calc
        _ = u (k + 1) * t * (1 / 2) +
            v (k + 1) * (stepCoeff k * t / 2) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hs hu)
          (mul_le_mul_of_nonneg_left hd hv)
    · calc
        _ ≤ u (k + 1) * t * 1 + v (k + 1) * (stepCoeff k * t) :=
          add_le_add (mul_le_mul_of_nonneg_left hr' hu)
            (mul_le_mul_of_nonneg_left he hv)
        _ = _ := by ring

theorem bounds (n : ℕ) (_hn : 2 ≤ n) (t : ℝ) (ht : 0 ≤ t)
    (hsmall : t * (n : ℝ) * ((n : ℝ) + 2) ≤ 1 / 2) :
    1 - (n : ℝ) * ((n : ℝ) + 2) * t ≤ S n t ∧ S n t ≤ 1 ∧
    (2 * (n : ℝ) + 3) * t / 2 ≤ «delta» (n + 1) t ∧
    «delta» (n + 1) t ≤ (2 * (n : ℝ) + 3) * t := by
  have h : totalCoeff n * t ≤ 1 / 2 := by
    unfold totalCoeff
    rw [mul_comm _ t, ← mul_assoc]
    exact hsmall
  exact estimates n t ht h

private theorem S_pos (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (h : totalCoeff n * t ≤ 1 / 2) : 0 < S n t := by
  have hl := (estimates n t ht h).1
  linarith only [hl, h]

theorem R_pos (n : ℕ) : 0 < R n := by
  unfold R
  exact one_div_pos.mpr (u_pos n)

theorem R_lower (n : ℕ) : 1 / 3 ≤ R n := by
  have hu : u n ≤ 3 := by
    unfold u
    have hd : 0 < (2 * (n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    apply (div_le_iff₀ hd).mpr
    have h0 : 0 ≤ (n : ℝ) := by positivity
    nlinarith only [h0, sq_nonneg (n : ℝ)]
  exact one_div_le_one_div_of_le (u_pos n) hu

theorem W_pos (n : ℕ) : 0 < W n := by
  unfold W
  positivity

theorem W_inv_le (n : ℕ) (hn : 0 < (n : ℝ)) :
    1 / W n ≤ 1 / (4 * (n : ℝ) ^ 3) := by
  have hd : 0 < 4 * (n : ℝ) ^ 3 := by positivity
  apply one_div_le_one_div_of_le hd
  unfold W
  nlinarith only [hn, sq_nonneg (n : ℝ)]

private theorem small_of_interval (n : ℕ) (hn : 1 ≤ (n : ℝ))
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / (6 * (n : ℝ) ^ 2)) :
    totalCoeff n * t ≤ 1 / 2 := by
  have h0 : 0 < (n : ℝ) := by linarith only [hn]
  have hd : 0 < 6 * (n : ℝ) ^ 2 := by positivity
  have hm := (le_div_iff₀ hd).mp hu
  have hc := mul_nonneg (mul_nonneg ht h0.le) (sub_nonneg.mpr hn)
  unfold totalCoeff
  nlinarith only [hm, hc]

private theorem right_le (n : ℕ) (hn : 3 ≤ n) :
    1 / (n : ℝ) ^ 4 ≤ 1 / (6 * (n : ℝ) ^ 2) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) := by linarith only [h3]
  have hs : (6 : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith only [h3, sq_nonneg ((n : ℝ) - 3)]
  have hd : 0 < 6 * (n : ℝ) ^ 2 := by positivity
  apply one_div_le_one_div_of_le hd
  calc
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by ring

theorem Q_zero_neg (n : ℕ) : Q n 0 < 0 := by
  obtain ⟨hs, hs', hd, hd'⟩ := estimates n 0 le_rfl (by norm_num)
  simp only [mul_zero, sub_zero, zero_div] at hs hd hd'
  unfold Q
  rw [le_antisymm hs' hs, le_antisymm hd' hd, mul_zero, add_zero, mul_one]
  exact sub_neg.mpr (one_div_pos.mpr (W_pos n))

theorem Q_right_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < Q n (1 / (n : ℝ) ^ 4) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) := by linarith only [h3]
  have h1 : 1 ≤ (n : ℝ) := by linarith only [h3]
  let t : ℝ := 1 / (n : ℝ) ^ 4
  have ht : 0 < t := by
    dsimp only [t]
    positivity
  have hm := small_of_interval n h1 t ht.le (right_le n hn)
  obtain ⟨_, hs, hd, _⟩ := estimates n t ht.le hm
  have hw : 1 / W n ≤ (n : ℝ) / 4 * t := by
    calc
      _ ≤ 1 / (4 * (n : ℝ) ^ 3) := W_inv_le n h0
      _ = _ := by
        dsimp only [t]
        field_simp [h0.ne']
  have hp : 0 ≤ 1 / W n + t :=
    (add_pos (one_div_pos.mpr (W_pos n)) ht).le
  have hsub : (1 / W n + t) * S n t ≤ (n : ℝ) / 4 * t + t := by
    calc
      _ ≤ (1 / W n + t) * 1 := mul_le_mul_of_nonneg_left hs hp
      _ = 1 / W n + t := mul_one _
      _ ≤ _ := add_le_add hw le_rfl
  have hd0 : 0 ≤ stepCoeff n * t / 2 :=
    div_nonneg (mul_nonneg (stepCoeff_pos n).le ht.le) (by norm_num)
  have hr : 0 ≤ 2 * R n := mul_nonneg (by norm_num) (R_pos n).le
  have hlead : 2 * (1 / 3 : ℝ) * (stepCoeff n * t / 2) ≤
      2 * R n * «delta» (n + 1) t :=
    mul_le_mul (mul_le_mul_of_nonneg_left (R_lower n)
      (by norm_num : (0 : ℝ) ≤ 2)) hd hd0 hr
  change 0 < Q n t
  unfold Q
  calc
    0 < 5 * (n : ℝ) * t / 12 := by positivity
    _ = 2 * (1 / 3 : ℝ) * (stepCoeff n * t / 2) -
        ((n : ℝ) / 4 * t + t) := by
      unfold stepCoeff
      ring
    _ ≤ _ := sub_le_sub hlead hsub

private theorem continuous_pair (n : ℕ) :
    Continuous (S n) ∧ Continuous («delta» n) := by
  induction n with
  | zero =>
    constructor
    · change Continuous (fun _ : ℝ => (1 : ℝ))
      exact continuous_const
    · change Continuous (fun _ : ℝ => (0 : ℝ))
      exact continuous_const
  | succ k ih =>
    have hu : Continuous (fun t : ℝ => u k * t) :=
      continuous_const.mul continuous_id
    have hv : Continuous (fun _ : ℝ => v k) := continuous_const
    have hd : Continuous («delta» (k + 1)) := by
      change Continuous (fun t : ℝ => u k * t * S k t + v k * «delta» k t)
      exact (hu.mul ih.1).add (hv.mul ih.2)
    refine ⟨?_, hd⟩
    change Continuous (fun t : ℝ => S k t - «delta» (k + 1) t)
    exact ih.1.sub hd

theorem continuous_Q (n : ℕ) : Continuous (Q n) := by
  have hr : Continuous (fun _ : ℝ => 2 * R n) := continuous_const
  have hw : Continuous (fun t : ℝ => 1 / W n + t) :=
    continuous_const.add continuous_id
  change Continuous (fun t : ℝ =>
    2 * R n * «delta» (n + 1) t - (1 / W n + t) * S n t)
  exact (hr.mul (continuous_pair (n + 1)).2).sub
    (hw.mul (continuous_pair n).1)

theorem exists_root (n : ℕ) (hn : 3 ≤ n) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / (n : ℝ) ^ 4 ∧ Q n t = 0 := by
  have hu : 0 ≤ 1 / (n : ℝ) ^ 4 := by positivity
  have hz : (0 : ℝ) ∈ Set.Icc (Q n 0) (Q n (1 / (n : ℝ) ^ 4)) :=
    ⟨(Q_zero_neg n).le, (Q_right_pos n hn).le⟩
  obtain ⟨t, ht, he⟩ :=
    intermediate_value_Icc hu (continuous_Q n).continuousOn hz
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, ht.2, he⟩
  intro h
  subst t
  exact (Q_zero_neg n).ne he

theorem delta_cross (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y)
    (hy : (k : ℝ) * ((k : ℝ) + 2) * y ≤ 1 / 2) :
    u k * (y - x) * S k x * S k y ≤
      «delta» (k + 1) y * S k x - «delta» (k + 1) x * S k y := by
  have hy0 := hx.trans hxy.le
  induction k with
  | zero =>
    rw [delta_succ 0 y, delta_succ 0 x, delta_zero y, delta_zero x]
    exact le_of_eq (by ring)
  | succ k ih =>
    have hmy := prev_small k y hy0 hy
    have hmx := (mul_le_mul_of_nonneg_left hxy.le
      (totalCoeff_nonneg k)).trans hmy
    have hsx := S_pos k x hx hmx
    have hsy := S_pos k y hy0 hmy
    have hp : 0 ≤ u k * (y - x) * S k x * S k y :=
      (mul_pos (mul_pos (mul_pos (u_pos k) (sub_pos.mpr hxy)) hsx) hsy).le
    have hc := hp.trans (ih hmy)
    calc
      _ ≤ u (k + 1) * (y - x) * S (k + 1) x * S (k + 1) y +
          v (k + 1) * («delta» (k + 1) y * S k x -
            «delta» (k + 1) x * S k y) :=
        le_add_of_nonneg_right (mul_nonneg (v_nonneg (k + 1)) hc)
      _ = _ := by
        rw [delta_succ (k + 1) y, delta_succ (k + 1) x,
          S_succ k x, S_succ k y]
        ring

theorem Q_cross (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y)
    (hy : (n : ℝ) * ((n : ℝ) + 2) * y ≤ 1 / 2) :
    0 < Q n y * S n x - Q n x * S n y := by
  have hy0 := hx.trans hxy.le
  have hmy : totalCoeff n * y ≤ 1 / 2 := hy
  have hmx := (mul_le_mul_of_nonneg_left hxy.le
    (totalCoeff_nonneg n)).trans hmy
  have hsx := S_pos n x hx hmx
  have hsy := S_pos n y hy0 hmy
  let z := (y - x) * S n x * S n y
  have hz : 0 < z := mul_pos (mul_pos (sub_pos.mpr hxy) hsx) hsy
  have hu : R n * u n = 1 := by
    unfold R
    exact div_mul_cancel₀ 1 (u_pos n).ne'
  have hr : 0 ≤ 2 * R n := mul_nonneg (by norm_num) (R_pos n).le
  have hd := mul_le_mul_of_nonneg_left (delta_cross n x y hx hxy hy) hr
  have hm : 2 * z = 2 * R n * (u n * (y - x) * S n x * S n y) := by
    calc
      2 * z = 2 * (R n * u n) * z := by rw [hu, mul_one]
      _ = _ := by
        dsimp only [z]
        ring
  calc
    0 < 2 * z - z := by linarith only [hz]
    _ = 2 * R n * (u n * (y - x) * S n x * S n y) - z := by rw [hm]
    _ ≤ 2 * R n * («delta» (n + 1) y * S n x -
        «delta» (n + 1) x * S n y) - z := sub_le_sub hd le_rfl
    _ = _ := by
      dsimp only [z, Q]
      ring

theorem root_unique (n : ℕ) (hn : 3 ≤ n) (x y : ℝ)
    (hx : 0 ≤ x) (hxu : x ≤ 1 / (6 * (n : ℝ) ^ 2))
    (hy : 0 ≤ y) (hyu : y ≤ 1 / (6 * (n : ℝ) ^ 2))
    (hqx : Q n x = 0) (hqy : Q n y = 0) : x = y := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) := by linarith only [h3]
  rcases lt_trichotomy x y with h | h | h
  · have hc := Q_cross n x y hx h (small_of_interval n h1 y hy hyu)
    simp [hqx, hqy] at hc
  · exact h
  · have hc := Q_cross n y x hy h (small_of_interval n h1 x hx hxu)
    simp [hqx, hqy] at hc

theorem existsUnique_root (n : ℕ) (hn : 3 ≤ n) :
    ∃! t : ℝ, 0 ≤ t ∧ t ≤ 1 / (6 * (n : ℝ) ^ 2) ∧ Q n t = 0 := by
  obtain ⟨t, ht, hu, hz⟩ := exists_root n hn
  have hi := hu.trans (right_le n hn)
  refine ⟨t, ⟨ht.le, hi, hz⟩, ?_⟩
  rintro y ⟨hy, hyu, hqy⟩
  exact root_unique n hn y t hy hyu ht.le hi hqy hz

/-- Root isolation and the short interval witness alone obstruct a
uniform first-gap bound. No family of Jacobi arrays is assumed. -/
theorem no_small_pairs (P : ℕ → ℝ → ℝ)
    (near : ∀ n : ℕ, 4 ≤ n → ∃ z : ℝ, 0 < z ∧ z ≤ 1 / (n : ℝ)^4 ∧ P n z = 0)
    (unique : ∀ (n : ℕ), 4 ≤ n → ∀ x y : ℝ, 0 < x → x < y →
      y ≤ 1 / (6 * (n : ℝ)^2) → P n x = 0 → P n y = 0 → False) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 2 ∧ P n x = 0 ∧ P n y = 0 ∧
      (∀ z : ℝ, 0 < z → z < 2 → P n z = 0 → x ≤ z) ∧
      y - x ≤ C * Real.sqrt (x * (2 - x)) / (n : ℝ) := by
  rintro ⟨C, hC, N, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (max 4 (24 * C)))
  obtain ⟨hN, hm⟩ := max_lt_iff.mp hn
  obtain ⟨hn4, hc⟩ := max_lt_iff.mp hm
  have hn' : 4 ≤ n := by exact_mod_cast hn4.le
  have hp : (0 : ℝ) < n := by linarith
  have hsq : (16 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have h4 : (1 : ℝ) ≤ (n : ℝ)^4 := by nlinarith [sq_nonneg ((n : ℝ)^2 - 1)]
  obtain ⟨z, hz, hzu, hzr⟩ := near n hn'
  have hz2 : z < 2 := by
    apply lt_of_le_of_lt hzu
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  obtain ⟨x, y, hx, hxy, _, px, py, first, small⟩ :=
    h n (by exact_mod_cast hN.le)
  have xbound := (first z hz hz2 hzr).trans hzu
  have ybound : 1 / (6 * (n : ℝ)^2) < y := by
    by_contra! hy
    exact unique n hn' x y hx hxy hy px py
  have half : 1 / (n : ℝ)^4 ≤ 1 / (12 * (n : ℝ)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (n : ℝ))]
  have gap : 1 / (12 * (n : ℝ)^2) < y - x := by
    have he : 1 / (6 * (n : ℝ)^2) = 2 * (1 / (12 * (n : ℝ)^2)) := by
      field_simp
      ring
    linarith only [he, ybound, xbound, half]
  have hs : Real.sqrt (x * (2 - x)) ≤ 2 / (n : ℝ)^2 := by
    calc
      _ ≤ Real.sqrt ((2 / (n : ℝ)^2)^2) := by
        apply Real.sqrt_le_sqrt
        have he : (2 / (n : ℝ)^2)^2 = 4 * (1 / (n : ℝ)^4) := by
          field_simp
          ring
        nlinarith only [he, xbound, hx, sq_nonneg x]
      _ = _ := Real.sqrt_sq (by positivity)
  have hx' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le) hp.le
  have bad := (gap.trans_le small).trans_le hx'
  apply (not_lt_of_ge _ ) bad
  field_simp
  linarith

theorem no_uniform_first_gap :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 2 ∧ Q n x = 0 ∧ Q n y = 0 ∧
      (∀ z : ℝ, 0 < z → z < 2 → Q n z = 0 → x ≤ z) ∧
      y - x ≤ C * Real.sqrt (x * (2 - x)) / (n : ℝ) := by
  apply no_small_pairs Q
  · exact fun n hn => exists_root n (by omega)
  · intro n hn x y hx hxy hy px py
    exact hxy.ne (root_unique n (by omega) x y hx.le (hxy.le.trans hy)
      (hx.trans hxy).le hy px py)

end JacobiRecurrence

end
