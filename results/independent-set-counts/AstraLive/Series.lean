import AstraLive.Envelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite geometric estimates suffice. The cutoff on leaf counts is arbitrary. -/

open Finset
namespace Spine

theorem w_pos : 0 < w := by norm_num [w]
theorem z_pos : 0 < z := by norm_num [z]

def tripleRatio (t e : ℚ) : ℚ := w^3*L t e/L (3*t+2*e) (2*t+e)
def singleRatio (a : ℕ) (t e : ℚ) : ℚ := z*w^(a+1)*L t e/(22*2^a*t+13*e)
def factor (t e : ℚ) : ℚ := w^2*L t e/(22*(t+e)) + w^3*L t e/(22*(2*t+e))

private theorem geom (r c : ℚ) (hr : 0 ≤ r) (hu : r < 1) (hc : 0 ≤ c) (n d : ℕ) :
    ∑ i ∈ range n, r^(i+d)*c ≤ r^d/(1-r)*c := by
  have hh : 0 < 1-r := sub_pos.mpr hu
  suffices h : (∑ i ∈ range n, r^(i+d)*c) * (1-r) = (r^d - r^(n+d))*c by
    apply le_of_mul_le_mul_right _ hh
    rw [h, div_mul_eq_mul_div, div_mul_cancel₀ _ hh.ne']
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, Nat.succ_add, pow_succ]
    ring

variable {t e : ℚ}

private theorem tail (ht : 0 < t) (he : 0 < e) (a : ℕ) :
    term a t e ≤ (w/2)^a * factor t e := by
  have hw := w_pos
  have hL : 0 < L t e := by unfold L; positivity
  unfold term factor
  rw [mul_add ((w/2)^a)]
  apply add_le_add
  · apply le_trans (div_le_div_of_nonneg_left (by positivity)
        (show 0 < 22*2^a*(t+e) by positivity) (le_add_of_nonneg_right (by positivity)))
    rw [div_pow, pow_add]
    exact le_of_eq (by field_simp)
  · apply le_trans (div_le_div_of_nonneg_left (by positivity)
        (show 0 < 22*2^a*(2*t+e) by positivity) (le_add_of_nonneg_right (by positivity)))
    rw [div_pow, pow_add]
    exact le_of_eq (by field_simp)

private theorem single (ht : 0 < t) (he : 0 < e) (hle : e ≤ t) (a : ℕ) :
    singleRatio a t e ≤ (w/2)^a * (z*w) := by
  have hw := w_pos
  have hz := z_pos
  have hL : 0 < L t e := by unfold L; positivity
  have hle' : L t e ≤ 22*t := by unfold L; linarith
  unfold singleRatio
  refine (div_le_div_of_nonneg_left (by positivity)
    (show 0 < 22*2^a*t by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
  rw [div_pow, pow_succ]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ z*(w^a*w)*(22*t) := mul_le_mul_of_nonneg_left hle' (by positivity)
    _ = _ := by field_simp

private theorem tail_sum (ht : 0 < t) (he : 0 < e) (n : ℕ) :
    ∑ i ∈ range (4+n), term (i+1) t e ≤
    (term 1 t e + term 2 t e + term 3 t e + term 4 t e) +
      (w/2)^5/(1-w/2)*factor t e := by
  rw [sum_range_add]
  apply add_le_add
  · simp [sum_range_succ]
  · have hw := w_pos
    have hL : 0 < L t e := by unfold L; positivity
    apply le_trans _ (geom (w/2) (factor t e) (by positivity) (by norm_num [w])
      (by unfold factor; positivity) n 5)
    apply sum_le_sum
    intro i _
    rw [show 4+i+1 = i+5 by omega]
    exact tail ht he _

theorem batch_bound (ht : 0 < t) (he : e ≤ t) (hl : t ≤ 2*e) (n : ℕ) :
    tripleRatio t e +
      (∑ i ∈ range (4+n), (singleRatio (i+1) t e + term (i+1) t e)) ≤ 999/1000 := by
  have hp : 0 < e := by linarith
  have hs : ∑ i ∈ range (4+n), singleRatio (i+1) t e ≤ z*w^2/(2-w) := by
    calc
      _ ≤ ∑ i ∈ range (4+n), (w/2)^(i+1)*(z*w) :=
        sum_le_sum (fun i _ ↦ single ht hp he _)
      _ ≤ (w/2)^1/(1-w/2)*(z*w) :=
        geom _ _ (by norm_num [w]) (by norm_num [w]) (by norm_num [w,z]) _ _
      _ = _ := by norm_num [w,z]
  rw [sum_add_distrib]
  apply le_trans _ (envelope_bound t e ht he hl)
  unfold envelope
  change tripleRatio t e + _ ≤ tripleRatio t e + _ + _ * factor t e + _
  linarith only [tail_sum ht hp n, hs]

end Spine
