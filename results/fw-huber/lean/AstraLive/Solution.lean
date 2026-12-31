import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset

private lemma fwDirRoot {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply le_of_not_gt
  intro hgt
  have hp : 0 < (a - b) * (a + b) :=
    mul_pos (sub_pos.mpr hgt) (by linarith only [hb, hgt])
  nlinarith only [h, hp]

private lemma fwDirSquare {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hp : 0 ≤ (b - a) * (b + a) :=
    mul_nonneg (sub_nonneg.mpr hab) (by linarith only [ha, hab])
  nlinarith only [hp]

private lemma fwDirCross (l w v : ℝ) (hl : 0 < l) (hs : 5 * l ^ 2 = 1)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hu : w ^ 2 + v ^ 2 = 1) :
    (w - 2 * l) * (v - l) ≤ 0 := by
  rcases le_total v l with h | h
  · have h' : 2 * l ≤ w :=
      fwDirRoot hw (by nlinarith only [hu, hs, fwDirSquare hv h])
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') (sub_nonpos.mpr h)
  · have h' : w ≤ 2 * l :=
      fwDirRoot (by linarith only [hl]) (by nlinarith only [hu, hs, fwDirSquare hl.le h])
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (sub_nonneg.mpr h)

lemma fwDirection (l b x y w v : ℝ)
    (hl : 0 < l) (hs : 5 * l ^ 2 = 1) (hb : b = 1 / 2 + l / 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hbnd : x + y ≤ b)
    (hw : 0 ≤ w) (hv : v = (b - min x y) * w) (hu : w ^ 2 + v ^ 2 = 1) :
    1 / 4 ≤ v ∧ v ≤ b ∧ |v - l| ≤ |min x y - l / 2| ∧
      |min x y - l / 2| ^ 2 ≤ 8 * (5 * l / 2 - w - v / 2) := by
  have hl₁ : 1 / 3 ≤ l := fwDirRoot hl.le (by nlinarith only [hs])
  have hl₂ : l ≤ 1 / 2 := fwDirRoot (by norm_num) (by nlinarith only [hs])
  have hm : 0 ≤ min x y := le_min hx hy
  have hlo : 1 / 3 ≤ b - min x y := by
    linarith only [min_le_left x y, min_le_right x y, hbnd, hb, hl₁]
  have hi : b - min x y ≤ 1 := by linarith only [hm, hb, hl₂]
  have hpos : 0 ≤ b - min x y := by linarith only [hlo]
  have hv₀ : 0 ≤ v := by
    rw [hv]
    exact mul_nonneg hpos hw
  have hw₁ : w ≤ 1 := fwDirRoot (by norm_num) (by nlinarith only [hu, sq_nonneg v])
  have hvw : v ≤ w := by
    rw [hv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hi hw
  have hwv : w ≤ 3 * v := by
    nlinarith only [hv, mul_le_mul_of_nonneg_right hlo hw]
  have hvl : 1 / 4 ≤ v :=
    fwDirRoot hv₀ (by nlinarith only [hu, fwDirSquare hw hwv])
  have hvb : v ≤ b := by
    rw [hv]
    have h := mul_le_mul_of_nonneg_left hw₁ hpos
    rw [mul_one] at h
    exact h.trans (sub_le_self _ hm)
  have hdet : (w - 2 * v) ^ 2 = 4 * w ^ 2 * (min x y - l / 2) ^ 2 := by
    rw [hv, hb]
    ring
  refine ⟨hvl, hvb, ?_, ?_⟩
  · have hupper : (w - 2 * v) ^ 2 ≤ 4 * (min x y - l / 2) ^ 2 := by
      rw [hdet]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hu, sq_nonneg v]) (sq_nonneg _)
    apply fwDirRoot (abs_nonneg _)
    simp only [sq_abs]
    nlinarith only [hupper, fwDirCross l w v hl hs hw hv₀ hu, sq_nonneg (w - 2 * l)]
  · have hlower : 2 * (min x y - l / 2) ^ 2 ≤ (w - 2 * v) ^ 2 := by
      rw [hdet]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hu, fwDirSquare hv₀ hvw])
        (sq_nonneg _)
    have hdot : 2 * w + v ≤ 5 * l :=
      fwDirRoot (by linarith only [hl]) (by nlinarith only [hu, hs, sq_nonneg (w - 2 * v)])
    have hbound : 0 ≤ 8 - (5 * l + (2 * w + v)) := by
      linarith only [hl₂, hdot]
    have hprod := mul_nonneg (sub_nonneg.mpr hdot) hbound
    rw [sq_abs]
    nlinarith only [hlower, hprod, hu, hs]

lemma fwPotYoung (u a : ℝ) (hu : 0 < u) :
    32 * a ≤ 256 * (u * a ^ 2) + 1 / u := by
  have h : 32 * a - 256 * (u * a ^ 2) ≤ 1 / u := by
    rw [le_div_iff₀ hu]
    nlinarith only [sq_nonneg (16 * u * a - 1)]
  linarith only [h]

lemma fwPotStep (k d dn z zn a an r s u : ℝ) (hk : 0 ≤ k)
    (hstep : 1 / (2 * (k + 2)) ≤ d + dn)
    (hrel : dn ≤ zn + 2 * an)
    (hprop : (k + 2) * zn ≤ k * z + 2 * a)
    (hc : (k + 1) * a ^ 2 ≤ 16 * (s - r))
    (hcn : (k + 2) * an ^ 2 ≤ 16 * (u - s)) :
    4096 * r + 2048 * s - 4 * (d + 2 * k * z) + 1 / (k + 2) ≤
      4096 * s + 2048 * u - 4 * (dn + 2 * (k + 1) * zn) := by
  have hk2 : 0 < k + 2 := by linarith only [hk]
  have hrec : 1 / (k + 2) ≤ 2 * (d + dn) := by
    rw [div_le_iff₀ hk2]
    rw [div_le_iff₀ (show 0 < 2 * (k + 2) by positivity)] at hstep
    nlinarith only [hstep]
  have hdrift : 2 * ((dn + 2 * (k + 1) * zn) - (d + 2 * k * z)) +
      1 / (k + 2) ≤ 8 * (a + an) := by
    nlinarith only [hrec, hrel, hprop]
  have hc' : (k + 2) * a ^ 2 ≤ 32 * (s - r) := by
    nlinarith only [hc, mul_nonneg hk (sq_nonneg a)]
  have ha : 32 * a ≤ 8192 * (s - r) + 1 / (k + 2) := by
    linarith only [fwPotYoung (k + 2) a hk2, hc']
  have han : 32 * an ≤ 4096 * (u - s) + 1 / (k + 2) := by
    linarith only [fwPotYoung (k + 2) an hk2, hcn]
  linarith only [hdrift, ha, han]

lemma fwHarmonic (d Z A R : ℕ → ℝ)
    (hd : ∀ t, 0 ≤ d t) (hz : ∀ t, 0 ≤ Z t)
    (hd0 : d 0 = 0) (hr0 : R 0 = 0)
    (hstep : ∀ t : ℕ, 1 / (2 * ((t : ℝ) + 2)) ≤ d t + d (t + 1))
    (hrel : ∀ t, d t ≤ Z t + 2 * A t)
    (hprop : ∀ t : ℕ, ((t : ℝ) + 2) * Z (t + 1) ≤ t * Z t + 2 * A t)
    (hcost : ∀ t : ℕ, ((t : ℝ) + 1) * A t ^ 2 ≤ 16 * (R (t + 1) - R t))
    (n : ℕ) :
    ∑ t ∈ range n, (1 : ℝ) / (t + 2 : ℝ) ≤ 6144 * R (n + 1) := by
  let F (t : ℕ) : ℝ :=
    4096 * R t + 2048 * R (t + 1) - 4 * (d t + 2 * (t : ℝ) * Z t)
  have hmono (t : ℕ) : R t ≤ R (t + 1) := by
    have hpos : 0 ≤ ((t : ℝ) + 1) * A t ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith only [hpos, hcost t]
  have hzero : 0 ≤ F 0 := by
    have h := hmono 0
    rw [hr0] at h
    simp only [F, Nat.cast_zero, hr0, hd0, zero_mul, mul_zero, zero_add, sub_zero]
    linarith only [h]
  have hinc (t : ℕ) : F t + (1 : ℝ) / (t + 2 : ℝ) ≤ F (t + 1) := by
    have hc := hcost (t + 1)
    rw [Nat.cast_add, Nat.cast_one] at hc
    have hcn : ((t : ℝ) + 2) * A (t + 1) ^ 2 ≤ 16 * (R (t + 1 + 1) - R (t + 1)) := by
      rw [show (t : ℝ) + 2 = (t : ℝ) + 1 + 1 by ring]
      exact hc
    simpa only [F, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (fwPotStep (t : ℝ) (d t) (d (t + 1)) (Z t) (Z (t + 1))
        (A t) (A (t + 1)) (R t) (R (t + 1)) (R (t + 1 + 1))
        (Nat.cast_nonneg t) (hstep t) (hrel (t + 1)) (hprop t) (hcost t) hcn)
  have hsum (m : ℕ) : ∑ t ∈ range m, (1 : ℝ) / (t + 2 : ℝ) ≤ F m := by
    induction m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact hzero
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add ih (le_refl ((1 : ℝ) / (m + 2 : ℝ)))).trans (hinc m)
  refine (hsum n).trans ?_
  dsimp only [F]
  have hterm : 0 ≤ 2 * (n : ℝ) * Z n := mul_nonneg (by positivity) (hz n)
  linarith only [hmono n, hd n, hterm]

private lemma fwRecBounds (t x y X Y b v : ℝ)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ b)
    (hv : 0 ≤ v) (hb : v ≤ b)
    (hX : (t + 2) * X = t * x + 2 * v)
    (hY : (t + 2) * Y = t * y) :
    0 ≤ X ∧ 0 ≤ Y ∧ X + Y ≤ b := by
  have ht2 : 0 < t + 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have hneg := mul_neg_of_pos_of_neg ht2 (lt_of_not_ge h)
    rw [hX] at hneg
    exact (not_lt_of_ge (add_nonneg (mul_nonneg ht hx)
      (mul_nonneg (by norm_num) hv))) hneg
  · by_contra h
    have hneg := mul_neg_of_pos_of_neg ht2 (lt_of_not_ge h)
    rw [hY] at hneg
    exact (not_lt_of_ge (mul_nonneg ht hy)) hneg
  · have hscaled : (t + 2) * (X + Y) ≤ (t + 2) * b := by
      calc
        (t + 2) * (X + Y) = t * (x + y) + 2 * v := by
          rw [mul_add, hX, hY]
          ring
        _ ≤ t * b + 2 * b := add_le_add (mul_le_mul_of_nonneg_left hxy ht)
            (mul_le_mul_of_nonneg_left hb (by norm_num))
        _ = (t + 2) * b := by ring
    by_contra h
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left (lt_of_not_ge h) ht2)

private lemma fwRecJump (t x y X Y v : ℝ)
    (ht : 0 ≤ t) (hv : 1 / 4 ≤ v)
    (hX : (t + 2) * X = t * x + 2 * v)
    (hY : (t + 2) * Y = t * y) :
    1 / (2 * (t + 2)) ≤ |x - y| + |X - Y| := by
  have hscaled : (1 : ℝ) / 2 ≤ (t + 2) * (|x - y| + |X - Y|) := by
    calc
      (1 : ℝ) / 2 ≤ 2 * v := by linarith only [hv]
      _ = t * (-(x - y)) + (t + 2) * (X - Y) := by
        rw [mul_sub, hX, hY]
        ring
      _ ≤ t * |x - y| + (t + 2) * |X - Y| :=
        add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) ht)
          (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      _ ≤ (t + 2) * (|x - y| + |X - Y|) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) le_rfl
  apply (div_le_iff₀ (show 0 < 2 * (t + 2) by positivity)).mpr
  calc
    (1 : ℝ) = 2 * (1 / 2 : ℝ) := by norm_num
    _ ≤ 2 * ((t + 2) * (|x - y| + |X - Y|)) :=
      mul_le_mul_of_nonneg_left hscaled (by norm_num)
    _ = (|x - y| + |X - Y|) * (2 * (t + 2)) := by ring

private lemma fwRecSplit (x y l : ℝ) :
    |x - y| ≤ |x + y - l| + 2 * |min x y - l / 2| := by
  have hz := le_abs_self (x + y - l)
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hz, neg_le_abs (x - l / 2)]
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hz, neg_le_abs (y - l / 2)]

private lemma fwRecDrift (t l s S v A : ℝ)
    (ht : 0 ≤ t) (hs : (t + 2) * S = t * s + 2 * v)
    (hv : |v - l| ≤ A) :
    (t + 2) * |S - l| ≤ t * |s - l| + 2 * A := by
  have h : (t + 2) * (S - l) = t * (s - l) + 2 * (v - l) := by
    rw [mul_sub, hs]
    ring
  calc
    (t + 2) * |S - l| = |(t + 2) * (S - l)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ t + 2 by positivity)]
    _ = |t * (s - l) + 2 * (v - l)| := by rw [h]
    _ ≤ |t * (s - l)| + |2 * (v - l)| := abs_add_le _ _
    _ ≤ t * |s - l| + 2 * A := by
      rw [abs_mul, abs_mul (2 : ℝ), abs_of_nonneg ht,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by norm_num))

private lemma fwRecCost (t l p P s S w v A : ℝ)
    (ht : 0 ≤ t) (hp : (t + 2) * P = t * p + 2 * w)
    (hs : (t + 2) * S = t * s + 2 * v)
    (ha : A ^ 2 ≤ 8 * (5 * l / 2 - w - v / 2)) :
    (t + 1) * A ^ 2 ≤
      16 * ((t + 1) * (t + 1 + 1) * (5 * l / 2 - P - S / 2) / 4 -
        t * (t + 1) * (5 * l / 2 - p - s / 2) / 4) := by
  have h : (t + 2) * (5 * l / 2 - P - S / 2) - t * (5 * l / 2 - p - s / 2) =
      2 * (5 * l / 2 - w - v / 2) := by
    calc
      _ = 5 * l - ((t + 2) * P - t * p) - ((t + 2) * S - t * s) / 2 := by ring
      _ = _ := by rw [hp, hs]; ring
  calc
    _ ≤ (t + 1) * (8 * (5 * l / 2 - w - v / 2)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 4 * (t + 1) * (2 * (5 * l / 2 - w - v / 2)) := by ring
    _ = _ := by rw [← h]; ring

private lemma fwRecCompare (l b p x y : ℝ) (hb : b = 1 / 2 + l / 2) :
    (5 * l / 2 - p - (x + y) / 2) / 4 ≤
      (3 - p + ((b - x) ^ 2 + (b - y) ^ 2) / 2) / 4 - (3 - 2 * l + 1 / 4) / 4 := by
  calc
    _ ≤ (5 * l / 2 - p - (x + y) / 2) / 4 +
        ((x - l / 2) ^ 2 + (y - l / 2) ^ 2) / 8 :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [hb]; ring

theorem AstraLive.huberCritical
    (l b : ℝ) (hl : 0 < l) (hs : 5 * l ^ 2 = 1) (hb : b = 1 / 2 + l / 2)
    (p x y w v : ℕ → ℝ)
    (p0 : p 0 = 0) (x0 : x 0 = 0) (y0 : y 0 = 0)
    (hw : ∀ t, 0 ≤ w t)
    (hv : ∀ t, v t = (b - min (x t) (y t)) * w t)
    (hu : ∀ t, w t ^ 2 + v t ^ 2 = 1)
    (hp : ∀ t : ℕ, ((t : ℝ) + 2) * p (t + 1) = t * p t + 2 * w t)
    (hr : ∀ t : ℕ,
      (x t ≤ y t ∧ ((t : ℝ) + 2) * x (t + 1) = t * x t + 2 * v t ∧
          ((t : ℝ) + 2) * y (t + 1) = t * y t) ∨
      (y t ≤ x t ∧ ((t : ℝ) + 2) * y (t + 1) = t * y t + 2 * v t ∧
          ((t : ℝ) + 2) * x (t + 1) = t * x t))
    (n : ℕ) :
    ∑ t ∈ range n, (1 : ℝ) / (t + 2 : ℝ) ≤
      6144 * ((n : ℝ) + 1) * (n + 2 : ℝ) *
        ((3 - p (n + 1) + ((b - x (n + 1)) ^ 2 + (b - y (n + 1)) ^ 2) / 2) / 4 -
         (3 - 2 * l + 1 / 4) / 4) := by
  have hinv (t : ℕ) : 0 ≤ x t ∧ 0 ≤ y t ∧ x t + y t ≤ b := by
    induction t with
    | zero =>
      rw [x0, y0]
      exact ⟨le_rfl, le_rfl, by linarith only [hl, hb]⟩
    | succ t ih =>
      obtain ⟨hx, hy, hxy⟩ := ih
      have ht : 0 ≤ (t : ℝ) := by positivity
      have hvb := fwDirection l b (x t) (y t) (w t) (v t)
        hl hs hb hx hy hxy (hw t) (hv t) (hu t)
      have hv0 : 0 ≤ v t := by linarith only [hvb.1]
      rcases hr t with ⟨_, hX, hY⟩ | ⟨_, hY, hX⟩
      · exact fwRecBounds t (x t) (y t) (x (t+1)) (y (t+1)) b (v t)
          ht hx hy hxy hv0 hvb.2.1 hX hY
      · have hyx : y t + x t ≤ b := by rw [add_comm]; exact hxy
        obtain ⟨hyn, hxn, hsum⟩ := fwRecBounds t (y t) (x t) (y (t+1)) (x (t+1)) b (v t)
          ht hy hx hyx hv0 hvb.2.1 hY hX
        exact ⟨hxn, hyn, by rw [add_comm]; exact hsum⟩
  have hdir (t : ℕ) := fwDirection l b (x t) (y t) (w t) (v t)
    hl hs hb (hinv t).1 (hinv t).2.1 (hinv t).2.2 (hw t) (hv t) (hu t)
  have hsum (t : ℕ) : ((t : ℝ) + 2) * (x (t+1) + y (t+1)) =
      t * (x t + y t) + 2 * v t := by
    rcases hr t with ⟨_, hX, hY⟩ | ⟨_, hY, hX⟩
    · rw [mul_add, hX, hY]
      ring
    · rw [mul_add, hX, hY]
      ring
  let d (t : ℕ) := |x t - y t|
  let Z (t : ℕ) := |x t + y t - l|
  let A (t : ℕ) := |min (x t) (y t) - l / 2|
  let R (t : ℕ) := (t : ℝ) * ((t : ℝ) + 1) * (5 * l / 2 - p t - (x t + y t) / 2) / 4
  have hd0 : d 0 = 0 := by simp [d, x0, y0]
  have hr0 : R 0 = 0 := by
    dsimp only [R]
    rw [p0]
    simp
  have hstep (t : ℕ) : 1 / (2 * ((t : ℝ) + 2)) ≤ d t + d (t + 1) := by
    dsimp only [d]
    rcases hr t with ⟨_, hX, hY⟩ | ⟨_, hY, hX⟩
    · exact fwRecJump t (x t) (y t) (x (t+1)) (y (t+1)) (v t)
        (by positivity) (hdir t).1 hX hY
    · rw [abs_sub_comm (x t) (y t), abs_sub_comm (x (t+1)) (y (t+1))]
      exact fwRecJump t (y t) (x t) (y (t+1)) (x (t+1)) (v t)
        (by positivity) (hdir t).1 hY hX
  have hrel (t : ℕ) : d t ≤ Z t + 2 * A t := fwRecSplit (x t) (y t) l
  have hprop (t : ℕ) : ((t : ℝ) + 2) * Z (t + 1) ≤ t * Z t + 2 * A t :=
    fwRecDrift t l (x t + y t) (x (t+1) + y (t+1)) (v t) (A t)
      (by positivity) (hsum t) (hdir t).2.2.1
  have hcost (t : ℕ) : ((t : ℝ) + 1) * A t ^ 2 ≤ 16 * (R (t + 1) - R t) := by
    simp only [R, Nat.cast_add, Nat.cast_one]
    exact fwRecCost t l (p t) (p (t+1)) (x t + y t) (x (t+1) + y (t+1)) (w t) (v t) (A t)
      (by positivity) (hp t) (hsum t) (hdir t).2.2.2
  have hh := fwHarmonic d Z A R (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    hd0 hr0 hstep hrel hprop hcost n
  refine le_trans hh ?_
  calc
    6144 * R (n + 1) =
        6144 * ((n : ℝ) + 1) * (n + 2 : ℝ) *
          ((5 * l / 2 - p (n + 1) - (x (n + 1) + y (n + 1)) / 2) / 4) := by
      simp only [R, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fwRecCompare l b (p (n + 1)) (x (n + 1)) (y (n + 1)) hb) (by positivity)
