import AstraLive.Euler
import Mathlib.Tactic.Ring

noncomputable section
open PowerSeries

namespace AbsoluteGap

private lemma coeff_theta (f : R) (n : ℕ) :
    coeff n (theta f) = (n : ℚ) * coeff n f := by
  unfold theta
  rw [← pow_one (X : R), coeff_X_pow_mul']
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_derivative, mul_comm]

private lemma coeff_iter (f : R) (n i : ℕ) :
    coeff n (theta^[i] f) = (n : ℚ)^i * coeff n f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', coeff_theta, ih, pow_succ]
    ring

private lemma extract (r d n : ℕ) (p : ℕ → ℕ → ℚ) (B : R) :
    coeff (n+r) (∑ i ∈ Finset.range (d+1), weight r p i * theta^[i] B) =
    ∑ j ∈ Finset.range (r+1), shifted p d j n * coeff (n+j) B := by
  simp only [weight, shifted, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjr := Finset.mem_range.mp hj
  have hm : r-j ≤ n+r := by omega
  have hk : n+r-(r-j) = n+j := by omega
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_assoc, coeff_X_pow_mul', ite_eq_left hm, hk, coeff_C_mul, coeff_iter, mul_assoc]

private lemma theta_mul (u v : R) :
    theta (u*v) = u * theta v + v * theta u := by
  unfold theta
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private lemma theta_dot {m : ℕ} (V Y : Fin m → R) :
    theta (dot V Y) = ∑ j, (V j * theta (Y j) + Y j * theta (V j)) := by
  simp only [← theta_mul]
  simp only [dot, theta, map_sum, Finset.mul_sum]

private lemma theta_pow_mul (D f : R) (k : ℕ) :
    D * theta (D^k * f) =
      D^(k+1) * theta f + k * theta D * (D^k * f) := by
  rw [theta_mul]
  cases k with
  | zero => simp [theta]
  | succ k =>
    simp only [theta, derivative_pow, Nat.succ_sub_one]
    ring

private lemma dot_step {m : ℕ} (D : R) (H : Fin m → Fin m → R)
    (V Y : Fin m → R) (k : ℕ)
    (hy : ∀ j, D * theta (Y j) = ∑ l, H j l * Y l) :
    dot (advance D H k V) Y =
      D * theta (dot V Y) - k * theta D * dot V Y := by
  rw [theta_dot]
  simp only [dot, advance, add_mul, sub_mul, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun l j => V j * H j l * Y l)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [mul_assoc (V j), ← Finset.mul_sum, ← hy]
  ring

private lemma row_step {m : ℕ} (D f : R) (H : Fin m → Fin m → R)
    (V Y : Fin m → R) (k : ℕ)
    (hy : ∀ j, D * theta (Y j) = ∑ l, H j l * Y l)
    (h : dot V Y = D^k * f) :
    dot (advance D H k V) Y = D^(k+1) * theta f := by
  rw [dot_step D H V Y k hy, h, theta_pow_mul, add_sub_cancel_right]

theorem certified_recurrence {m : ℕ} (r d : ℕ)
    (p : ℕ → ℕ → ℚ) (D B U : R) (H : Fin m → Fin m → R)
    (V : ℕ → Fin m → R) (Y : Fin m → R) (last : Fin m)
    (hd : D ≠ 0) (hl : Y last = 1)
    (hy : ∀ j, D * theta (Y j) = ∑ l, H j l * Y l)
    (hb : D * B = dot (V 0) Y)
    (hv : ∀ i < d, V (i+1) = advance D H (i+1) (V i))
    (hz : ∀ l, certificate r d p D V l =
        if l = last then D^(d+1) * U else 0)
    (hu : ∀ n, r ≤ n → coeff n U = 0) :
    ∀ n, ∑ j ∈ Finset.range (r+1),
        shifted p d j n * coeff (n+j) B = 0 := by
  have rows (i : ℕ) (hi : i ≤ d) :
      dot (V i) Y = D^(i+1) * theta^[i] B := by
    induction i with
    | zero => simpa using hb.symm
    | succ i ih =>
      rw [hv i hi, Function.iterate_succ_apply']
      exact row_step D _ H _ Y (i+1) hy (ih (by omega))
  have hzero : dot (certificate r d p D V) Y = D^(d+1) * U := by
    simp only [dot, hz, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [hl]
  have applied : (∑ i ∈ Finset.range (d+1), weight r p i * theta^[i] B) = U := by
    apply mul_left_cancel₀ (pow_ne_zero (d+1) hd)
    rw [← hzero]
    simp only [dot, certificate, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => D^(d-i) * weight r p i * V i j * Y j)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp only [mul_assoc (D^(d-i) * weight r p i), ← Finset.mul_sum]
    change _ = _ * dot (V i) Y
    rw [rows i hid]
    calc
      _ = D^((d-i)+(i+1)) * (weight r p i * theta^[i] B) := by
        rw [show d-i+(i+1) = d+1 by omega]
      _ = _ := by
        rw [pow_add]
        ring
  intro n
  rw [← extract, applied, hu (n+r) (by omega)]

end AbsoluteGap
