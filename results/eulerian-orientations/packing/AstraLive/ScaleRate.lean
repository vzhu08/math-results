import AstraLive.Smoothing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Real

namespace CircuitScale

def rate (R : ℝ) (n : ℕ) := R * (1 + 1 / (n : ℝ) ^ (1 / 10 : ℝ)) / n

def retain (n : ℕ) := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊

theorem rate_step (n r : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hN : (2 + 8 * (r : ℝ)) ^ 50 ≤ n)
    (hstep : R ≤ (n : ℝ) ^ (16 / 25 : ℝ)) :
    0 < retain n ∧ retain n < n ∧ 0 ≤ rate R (retain n) ∧
    (n : ℝ) * rate R n ≤ (retain n : ℝ) * rate R (retain n) *
      (1 - r * rate R (retain n) / 2) := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  let s : ℝ := (n : ℝ) ^ (1 / 50 : ℝ)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hn0 _
  have hpow (k : ℕ) (a : ℝ) (ha : (1 / 50 : ℝ) * (k : ℝ) = a) :
      s ^ k = (n : ℝ) ^ a := by
    dsimp only [s]
    rw [← ha, Real.rpow_mul hn0, Real.rpow_natCast]
  have hbase : 2 + 8 * (r : ℝ) ≤ s := by
    have hb : 0 ≤ 2 + 8 * (r : ℝ) := by positivity
    have h := Real.rpow_le_rpow (pow_nonneg hb 50) hN
      (show (0 : ℝ) ≤ 1 / 50 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb,
      show ((50 : ℕ) : ℝ) * (1 / 50 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hs2 : 2 ≤ s := by linarith only [hbase, hr0]
  have hs1 : 1 < s := by linarith only [hs2]
  have hs_le_pow (k : ℕ) (hk : 1 ≤ k) : s ≤ s ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ hs1.le hk
  have hs50 : s ^ 50 = (n : ℝ) := by
    rw [hpow 50 1 (by norm_num), Real.rpow_one]
  have hs40 : s ^ 40 = (n : ℝ) ^ (4 / 5 : ℝ) :=
    hpow 40 (4 / 5) (by norm_num)
  have hR32 : R ≤ s ^ 32 := by
    rw [hpow 32 (16 / 25) (by norm_num)]
    exact hstep
  have hfloor : (retain n : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by
    unfold retain
    exact Nat.floor_le (Real.rpow_nonneg hn0 _)
  have hfloor' : s ^ 40 < (retain n : ℝ) + 1 := by
    rw [hs40]
    unfold retain
    exact Nat.lt_floor_add_one _
  have hs40lo : 2 ≤ s ^ 40 := hs2.trans (hs_le_pow 40 (by decide))
  have ht1 : 1 ≤ (retain n : ℝ) := by
    linarith only [hs40lo, hfloor']
  have ht2 : s ^ 40 ≤ 2 * (retain n : ℝ) := by
    linarith only [ht1, hfloor']
  have htpos : 0 < (retain n : ℝ) := zero_lt_one.trans_le ht1
  have htn : (retain n : ℝ) < (n : ℝ) := by
    calc
      (retain n : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) := hfloor
      _ = s ^ 40 := hs40.symm
      _ < s ^ 50 := pow_lt_pow_right₀ hs1 (by decide : (40 : ℕ) < 50)
      _ = (n : ℝ) := hs50
  have hnpos : 0 < (n : ℝ) := htpos.trans htn
  let u : ℝ := (retain n : ℝ) ^ (1 / 10 : ℝ)
  let v : ℝ := (n : ℝ) ^ (1 / 10 : ℝ)
  have hu1 : 1 ≤ u :=
    Real.one_le_rpow ht1 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hu4 : u ≤ s ^ 4 := by
    calc
      u ≤ ((n : ℝ) ^ (4 / 5 : ℝ)) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow htpos.le hfloor (by norm_num)
      _ = (n : ℝ) ^ ((4 / 5 : ℝ) * (1 / 10)) := by
        rw [Real.rpow_mul hn0]
      _ = s ^ 4 := (hpow 4 ((4 / 5) * (1 / 10)) (by norm_num)).symm
  have huv : 2 * u ≤ v := by
    calc
      2 * u ≤ s * s ^ 4 := mul_le_mul hs2 hu4 hu0.le hs0
      _ = s ^ 5 := by ring
      _ = v := hpow 5 (1 / 10) (by norm_num)
  have hr4 : 8 * (r : ℝ) ≤ s ^ 4 := by
    linarith only [hbase, hs_le_pow 4 (by decide)]
  have hsize : 4 * (r : ℝ) * R * u ≤ (retain n : ℝ) := by
    have hbound : 8 * (r : ℝ) * R * u ≤ s ^ 40 := by
      calc
        8 * (r : ℝ) * R * u ≤ s ^ 4 * s ^ 32 * s ^ 4 :=
          mul_le_mul (mul_le_mul hr4 hR32 hR (pow_nonneg hs0 4))
            hu4 hu0.le (by positivity)
        _ = s ^ 40 := by ring
    linarith only [hbound, ht2]
  let A : ℝ := R * (1 + 1 / u)
  let B : ℝ := R * (1 + 1 / v)
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hA : A ≤ 2 * R := by
    have hinv : 1 / u ≤ 1 :=
      (div_le_iff₀ hu0).2 (by simpa only [one_mul] using hu1)
    have hu2 : 1 + 1 / u ≤ 2 := by linarith only [hinv]
    calc
      A ≤ R * 2 := mul_le_mul_of_nonneg_left hu2 hR
      _ = 2 * R := mul_comm _ _
  have h2u : 0 < 2 * u := by positivity
  have h2t : 0 < 2 * (retain n : ℝ) := by positivity
  have hgap : B + R / (2 * u) ≤ A := by
    have hinv : 1 / v ≤ 1 / (2 * u) :=
      one_div_le_one_div_of_le h2u huv
    have hb : B ≤ R * (1 + 1 / (2 * u)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) hR
    calc
      B + R / (2 * u) ≤ R * (1 + 1 / (2 * u)) + R / (2 * u) :=
        add_le_add hb le_rfl
      _ = A := by
        dsimp only [A]
        field_simp [hu0.ne']
        ring
  have hpen : (r : ℝ) * A ^ 2 / (2 * (retain n : ℝ)) ≤ R / (2 * u) := by
    rw [div_le_div_iff₀ h2t h2u]
    calc
      (r : ℝ) * A ^ 2 * (2 * u) ≤ (r : ℝ) * (2 * R) ^ 2 * (2 * u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA 2) hr0) h2u.le
      _ = R * (2 * (4 * (r : ℝ) * R * u)) := by ring
      _ ≤ R * (2 * (retain n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsize (by norm_num)) hR
  have hmain : B ≤ A - (r : ℝ) * A ^ 2 / (2 * (retain n : ℝ)) := by
    apply le_sub_iff_add_le.mpr
    exact (add_le_add le_rfl hpen).trans hgap
  have hcancel (x y : ℝ) (hy : 0 < y) : y * (x / y) = x := by
    rw [mul_comm, div_mul_cancel₀ _ hy.ne']
  refine ⟨Nat.cast_pos.mp htpos, Nat.cast_lt.mp htn, div_nonneg hA0 htpos.le, ?_⟩
  change (n : ℝ) * (B / (n : ℝ)) ≤
    (retain n : ℝ) * (A / (retain n : ℝ)) *
      (1 - (r : ℝ) * (A / (retain n : ℝ)) / 2)
  rw [hcancel B _ hnpos, hcancel A _ htpos]
  calc
    B ≤ A - (r : ℝ) * A ^ 2 / (2 * (retain n : ℝ)) := hmain
    _ = A * (1 - (r : ℝ) * (A / (retain n : ℝ)) / 2) := by
      field_simp [htpos.ne']

end CircuitScale

open Fintype
open scoped Classical
namespace CircuitPorts
open CircuitScale
variable {V : Type} {r : ℕ} [Fintype V]

theorem states_pos : 0 < card (State V r) := by
  have hf := Nat.factorial_pos r
  have hc := Nat.choose_pos (show r ≤ 2*r by omega)
  have h : 0 < card (Pairing (Slot r)) * 2 ^ r := by
    rw [pairing_count]
    exact Nat.mul_pos hc hf
  rw [card_fun]
  exact pow_pos (Nat.pos_of_mul_pos_right h) _

theorem Q_antitone (e : Pairing (Port V r)) : Antitone (Q e) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c _ => ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab)
    (Finset.sum_nonneg fun v _ => (visits_bounds e m c v).1))

theorem scaled_smoothing (e : Pairing (Port V r)) (R : ℝ) (hR : 0 ≤ R)
    (hN : (2 + 8 * (r : ℝ)) ^ 50 ≤ card V)
    (hstep : R ≤ (card V : ℝ) ^ (16 / 25 : ℝ)) :
    let t := retain (card V)
    ∃ G : (T : Finset V) → State {v // v ∉ T} r → Pairing (Port (↥T) r),
      (∀ T o, Induced e T o (G T o)) ∧
      (∑ T ∈ (Finset.univ : Finset V).powersetCard t,
        (∑ o : State {v // v ∉ T} r, (2 : ℝ) ^ Nat.card (Closed e T o) * Q (G T o) (rate R t)) /
          card (State {v // v ∉ T} r)) / Nat.choose (card V) t ≤ Q e (rate R (card V)) ∧
      Q e (rate R (card V)) ≤ Q e (R / card V) ∧
      Q e (R / card V) ≤ (Nat.card {c // Eulerian e c} : ℝ) /
        (((Nat.choose (2 * r) r : ℝ) / 2 ^ r) ^ card V) := by
  let t := retain (card V)
  obtain ⟨_,ht,hb,hscale⟩ := rate_step _ _ R hR hN hstep
  obtain ⟨G,hG,h⟩ := smoothing e _ _ t ht.le hb hscale
  refine ⟨G,hG,?_,Q_antitone e ?_,?_⟩
  · have hpos : 0 < (Nat.choose (card V) t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
    apply (div_le_iff₀ hpos).mpr
    exact h.trans_eq (mul_comm _ _)
  · unfold rate
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_add, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [orientation_Q]
    exact Q_antitone e (by positivity)

end CircuitPorts
