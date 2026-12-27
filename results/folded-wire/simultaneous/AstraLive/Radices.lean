import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
namespace FoldedWire

variable {I : Type*}

private def encode (s : Finset I) (w a : I → ℕ) := ∑ i ∈ s, w i * a i

private lemma encode_le (s : Finset I) (w : I → ℕ) {a C : I → ℕ} (ha : ∀ i, a i ≤ C i) :
    encode s w a ≤ encode s w C :=
  sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ha i)

private lemma last_digit {r a b x y : ℕ} (hx : x < r) (hy : y < r)
    (he : r*a + x = r*b + y) : a = b ∧ x = y := by
  rcases lt_trichotomy a b with h | h | h
  · have hle := Nat.mul_le_mul_left r (show a+1 ≤ b from h)
    rw [Nat.mul_succ] at hle
    omega
  · subst b
    exact ⟨rfl, Nat.add_left_cancel he⟩
  · have hle := Nat.mul_le_mul_left r (show b+1 ≤ a from h)
    rw [Nat.mul_succ] at hle
    omega

/-- Each added coordinate has weight one more than the previous maximum. -/
private lemma weights (C : I → ℕ) (s : Finset I) :
    ∃ w : I → ℕ, encode s w C + 1 = (∏ i ∈ s, (C i + 1)) ∧
      ∀ a b : I → ℕ, (∀ i, a i ≤ C i) → (∀ i, b i ≤ C i) →
        encode s w a = encode s w b → ∀ i ∈ s, a i = b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp [encode]
  | @insert i s hi ih =>
    obtain ⟨w, hw, hinj⟩ := ih
    let r := ∏ t ∈ s, (C t + 1)
    let v := fun t => if t = i then r else w t
    have hstep (a : I → ℕ) : encode (insert i s) v a = r * a i + encode s w a := by
      unfold encode
      rw [sum_insert hi, show v i = r by simp [v]]
      apply congrArg (r * a i + ·)
      refine sum_congr rfl fun t ht => ?_
      have hne : t ≠ i := fun h => hi (h ▸ ht)
      simp [v, hne]
    have hr : encode s w C < r := hw.le
    have hlt (a : I → ℕ) (ha : ∀ t, a t ≤ C t) : encode s w a < r :=
      (encode_le s w ha).trans_lt hr
    refine ⟨v, ?_, ?_⟩
    · rw [hstep, prod_insert hi, add_assoc, hw]
      dsimp only [r]
      ring
    · intro a b ha hb he t ht
      rw [hstep, hstep] at he
      obtain ⟨hd, hrest⟩ := last_digit (hlt a ha) (hlt b hb) he
      rcases mem_insert.mp ht with rfl | hts
      · exact hd
      · exact hinj a b ha hb hrest t hts

/-- A single numerator works in all three exponent ranges. In the upper two
ranges choose the correction so the remainder is a scaled division error. -/
private lemma approximate {m h Q U f : ℕ} (hQ : 2 ≤ Q) (hmQ : m ∣ Q)
    (hh : Q ^ (2 * (U + 1) + 1) ≤ h) (hf : f ≤ 2*U) :
    ∃ z : ℤ,
      (Q : ℤ) * |((h / Q^U : ℕ) : ℤ) * (Q : ℤ)^f + (m : ℤ) * (h : ℤ) * z -
        (if f = U then (h : ℤ) else 0)| ≤ (h : ℤ) := by
  let p := h / Q^U
  have hq : 0 < Q := by omega
  have hlow : p * Q^U ≤ h := Nat.div_mul_le_self _ _
  have hupp : h ≤ Q^U + p * Q^U := by
    have he := Nat.mod_add_div h (Q^U)
    rw [Nat.mul_comm (Q^U)] at he
    exact he.symm.le.trans (Nat.add_le_add_right (Nat.mod_lt _ (pow_pos hq U)).le _)
  by_cases hlt : f < U
  · refine ⟨0, ?_⟩
    rw [ite_eq_right hlt.ne, mul_zero, add_zero, sub_zero, abs_of_nonneg (by positivity)]
    have hsmall : Q * (p * Q^f) ≤ h := by
      calc
        _ = p * Q^(f+1) := by rw [pow_succ]; ring
        _ ≤ p * Q^U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hlt)
        _ ≤ _ := hlow
    exact_mod_cast hsmall
  have hge : U ≤ f := Nat.le_of_not_gt hlt
  have hz : ∃ z : ℤ, (m : ℤ) * h * z - (if f = U then (h : ℤ) else 0) =
      -((h : ℤ) * (Q : ℤ)^(f-U)) := by
    by_cases he : f = U
    · exact ⟨0, by simp [he]⟩
    · have hd : m ∣ Q^(f-U) := hmQ.trans (dvd_pow_self Q (by omega))
      obtain ⟨k, hk⟩ := hd
      have hk' : (Q : ℤ)^(f-U) = (m : ℤ) * k := by exact_mod_cast hk
      refine ⟨-(k : ℤ), ?_⟩
      rw [ite_eq_right he, hk']
      ring
  obtain ⟨z, hz⟩ := hz
  refine ⟨z, ?_⟩
  have hp : (Q : ℤ)^f = (Q : ℤ)^U * (Q : ℤ)^(f-U) := by
    rw [← pow_add, Nat.add_sub_of_le hge]
  have hlo : (p : ℤ) * (Q : ℤ)^U ≤ h := by exact_mod_cast hlow
  have hhi : (h : ℤ) - (p : ℤ) * (Q : ℤ)^U ≤ (Q : ℤ)^U := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hupp
  rw [add_sub_assoc, hz, hp]
  have herr : (p : ℤ) * ((Q : ℤ)^U * (Q : ℤ)^(f-U)) + -((h : ℤ) * (Q : ℤ)^(f-U)) =
      -(((h : ℤ) - (p : ℤ) * (Q : ℤ)^U) * (Q : ℤ)^(f-U)) := by ring
  rw [herr, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (by positivity))]
  calc
    _ ≤ (Q : ℤ) * ((Q : ℤ)^U * (Q : ℤ)^(f-U)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhi (by positivity)) (by positivity)
    _ = (Q : ℤ)^(f+1) := by rw [← hp, pow_succ']
    _ ≤ (h : ℤ) := by
      have hb : Q^(f+1) ≤ h := (Nat.pow_le_pow_right hq (by omega)).trans hh
      exact_mod_cast hb

end FoldedWire

theorem FoldedWire.radices
    {I : Type*} [Fintype I] (C : I → ℕ) (m h Q : ℕ)
    (_hm : 2 ≤ m) (hQ : 2 ≤ Q) (hmQ : m ∣ Q)
    (hh : Q ^ (2 * (∏ i, (C i + 1)) + 1) ≤ h) :
    ∃ (w : I → ℕ) (p : ℕ),
      (∑ i, w i * C i) + 1 = (∏ i, (C i + 1)) ∧
      ∀ a b : I → ℕ, (∀ i, a i ≤ C i) → (∀ i, b i ≤ C i) →
        ∃ z : ℤ,
          (Q : ℤ) * |(p : ℤ) * (Q : ℤ) ^ (∑ i, w i * (a i + (C i - b i))) +
            (m : ℤ) * (h : ℤ) * z - (if (∀ i, a i = b i) then (h : ℤ) else 0)| ≤ (h : ℤ) := by
  -- The correction uses divisibility alone, without a lower bound on m.
  obtain ⟨w, hw, hinj⟩ := FoldedWire.weights C univ
  let U := FoldedWire.encode univ w C
  change U + 1 = _ at hw
  rw [← hw] at hh
  refine ⟨w, h / Q^U, hw, ?_⟩
  intro a b ha hb
  let f := ∑ i, w i * (a i + (C i - b i))
  have hsum : f + FoldedWire.encode univ w b = U + FoldedWire.encode univ w a := by
    dsimp only [f, U, FoldedWire.encode]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← mul_add, add_assoc, Nat.sub_add_cancel (hb i), add_comm]
  have hmax : FoldedWire.encode univ w a ≤ U := FoldedWire.encode_le univ w ha
  have hiff : f = U ↔ ∀ i, a i = b i := by
    constructor
    · intro h
      exact fun i => hinj a b ha hb (by omega) i (mem_univ i)
    · intro h
      have heq := congrArg (FoldedWire.encode univ w) (funext h)
      omega
  simpa only [hiff] using FoldedWire.approximate (f := f) hQ hmQ hh (by omega)
