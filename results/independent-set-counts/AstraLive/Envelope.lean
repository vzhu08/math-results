import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact chord estimate for all admissible states. -/

namespace Spine
def w : ℚ := 1001/1000
def z : ℚ := 1/512
def L (t e : ℚ) : ℚ := 13*t+9*e

def term (a : ℕ) (t e : ℚ) : ℚ :=
  w^(a+2)*L t e/(22*2^a*(t+e)+13*t) +
  w^(a+3)*L t e/(22*2^a*(2*t+e)+13*(t+e))

def envelope (t e : ℚ) : ℚ :=
  w^3*L t e/L (3*t+2*e) (2*t+e) +
  (term 1 t e + term 2 t e + term 3 t e + term 4 t e) +
  ((w/2)^5/(1-w/2) * (w^2*L t e/(22*(t+e)) + w^3*L t e/(22*(2*t+e)))) +
  z*w^2/(2-w)

-- The last two arguments are the values at (1,1) and (2,1).
private def Chord (t e v x y : ℚ) : Prop :=
  L t e * v ≤ (2*e-t)*22*x + (t-e)*35*y

private theorem chord_add {t e v₁ v₂ x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : Chord t e v₁ x₁ y₁) (h₂ : Chord t e v₂ x₂ y₂) :
    Chord t e (v₁+v₂) (x₁+x₂) (y₁+y₂) := by
  unfold Chord at h₁ h₂ ⊢
  rw [mul_add]
  refine (add_le_add h₁ h₂).trans ?_
  exact le_of_eq (by ring)

private theorem chord_scale {t e v x y c : ℚ}
    (hc : 0 ≤ c) (h : Chord t e v x y) :
    Chord t e (c*v) (c*x) (c*y) := by
  unfold Chord at h ⊢
  calc
    L t e * (c*v) = c * (L t e * v) := by ring
    _ ≤ c * ((2*e-t)*22*x + (t-e)*35*y) :=
      mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

private theorem chord_const (t e c : ℚ) : Chord t e c c c := by
  unfold Chord L
  exact le_of_eq (by ring)

-- Clearing the three positive denominators leaves a square.
private theorem chord_fraction {t e c d p q : ℚ}
    (ha : 0 ≤ 2*e-t) (hb : 0 ≤ t-e) (hc : 0 ≤ c)
    (hd : 0 < d) (hp : 0 < p) (hq : 0 < q)
    (hD : d = (2*e-t)*p + (t-e)*q) :
    Chord t e (c*L t e/d) (c*L 1 1/p) (c*L 2 1/q) := by
  unfold Chord
  apply sub_nonneg.mp
  calc
    (0 : ℚ) ≤ (2*e-t)*(t-e)*c*(22*q-35*p)^2/(d*p*q) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) (sq_nonneg _))
        (mul_nonneg (mul_nonneg hd.le hp.le) hq.le)
    _ = (2*e-t)*22*(c*L 1 1/p) + (t-e)*35*(c*L 2 1/q) -
        L t e * (c*L t e/d) := by
      unfold L
      field_simp [ne_of_gt hd, ne_of_gt hp, ne_of_gt hq]
      rw [hD]
      ring

private theorem envelope_chord {t e : ℚ}
    (ht : 0 < t) (he : 0 < e)
    (ha : 0 ≤ 2*e-t) (hb : 0 ≤ t-e) :
    Chord t e (envelope t e) (envelope 1 1) (envelope 2 1) := by
  have hw : 0 ≤ w := by norm_num [w]
  have hterm (a : ℕ) :
      Chord t e (term a t e) (term a 1 1) (term a 2 1) := by
    unfold term
    apply chord_add <;> apply chord_fraction ha hb (pow_nonneg hw _)
    all_goals first | positivity | ring
  have hterms :=
    chord_add (chord_add (chord_add (hterm 1) (hterm 2)) (hterm 3)) (hterm 4)
  unfold envelope
  refine chord_add (chord_add (chord_add ?_ hterms) ?_) (chord_const t e _)
  · apply chord_fraction ha hb (pow_nonneg hw 3)
    · unfold L
      positivity
    · norm_num [L]
    · norm_num [L]
    · unfold L
      ring
  · apply chord_scale
    · norm_num [w]
    · apply chord_add <;> apply chord_fraction ha hb (pow_nonneg hw _)
      all_goals first | positivity | ring

private theorem envelope_one : envelope 1 1 ≤ 999/1000 := by
  norm_num [envelope, term, L, w, z]

private theorem envelope_two : envelope 2 1 ≤ 999/1000 := by
  norm_num [envelope, term, L, w, z]

theorem envelope_bound (t e : ℚ) (ht : 0 < t) (he : e ≤ t) (hl : t ≤ 2*e) :
    envelope t e ≤ 999/1000 := by
  have he' : 0 < e := by linarith only [ht, hl]
  have ha : 0 ≤ 2*e-t := sub_nonneg.mpr hl
  have hb : 0 ≤ t-e := sub_nonneg.mpr he
  have hL : 0 < L t e := by
    unfold L
    positivity
  have h := envelope_chord ht he' ha hb
  unfold Chord at h
  apply le_of_mul_le_mul_left _ hL
  calc
    L t e * envelope t e ≤
        (2*e-t)*22*envelope 1 1 + (t-e)*35*envelope 2 1 := h
    _ ≤ (2*e-t)*22*(999/1000) + (t-e)*35*(999/1000) :=
      add_le_add
        (mul_le_mul_of_nonneg_left envelope_one (mul_nonneg ha (by norm_num)))
        (mul_le_mul_of_nonneg_left envelope_two (mul_nonneg hb (by norm_num)))
    _ = L t e * (999/1000) := by
      unfold L
      ring
end Spine
