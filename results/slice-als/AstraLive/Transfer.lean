import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SliceALS

theorem transfer {n r : ℕ}
    (a b : Fin n → Fin r → ℝ) (l w u : Fin r → ℝ) (c : ℝ)
    (ha : ∀ v v' : Fin r → ℝ,
      (∀ i, ∑ k, a i k * v k = ∑ k, a i k * v' k) → v = v')
    (hb : ∀ v v' : Fin r → ℝ,
      (∀ j, ∑ k, b j k * v k = ∑ k, b j k * v' k) → v = v')
    (hl : ∀ k, l k ≠ 0) (hw : ∀ k, w k ≠ 0)
    (hz : ∀ k, c * w k + l k ≠ 0)
    (e f g d s x : Fin n → Fin r → ℝ) (z : Fin n → ℝ) :
    ((∀ i j, ∑ k, a i k * e j k = ∑ k, a i k * (l k * b j k)) ∧
     (∀ i j, ∑ k, a i k / w k * f j k = ∑ k, a i k * b j k) ∧
     (∀ j k, g j k = c * f j k + e j k) ∧
     (∀ i j, ∑ k, d i k * e j k = ∑ k, a i k * (l k * b j k)) ∧
     (∀ i j, (∑ k, s i k * f j k) + (∑ k, x i k * g j k) = ∑ k, a i k * b j k) ∧
     (∀ i k, s i k = 0) ∧
     (∀ i, z i = ∑ k, x i k * u k)) ↔
    ((∀ j k, e j k = l k * b j k) ∧
     (∀ j k, f j k = w k * b j k) ∧
     (∀ j k, g j k = (c * w k + l k) * b j k) ∧
     (∀ i k, d i k = a i k) ∧
     (∀ i k, s i k = 0) ∧
     (∀ i k, x i k = a i k / (c * w k + l k)) ∧
     (∀ i, z i = ∑ k, a i k / (c * w k + l k) * u k)) := by
  constructor
  · rintro ⟨he0, hf0, hg0, hd0, hx0, hs, hzu⟩
    have he (j : Fin n) (k : Fin r) : e j k = l k * b j k := by
      exact congrFun (ha (e j) (fun t => l t * b j t) (fun i => he0 i j)) k
    have hf (j : Fin n) (k : Fin r) : f j k = w k * b j k := by
      have h : (fun t => f j t / w t) = b j := by
        apply ha
        intro i
        rw [← hf0 i j]
        apply Finset.sum_congr rfl
        intro t _
        simp only [div_eq_mul_inv]
        ring
      have h' : f j k / w k = b j k := congrFun h k
      exact ((div_eq_iff (hw k)).mp h').trans (mul_comm _ _)
    have hg (j : Fin n) (k : Fin r) :
        g j k = (c * w k + l k) * b j k := by
      rw [hg0, hf, he]
      ring
    have hd (i : Fin n) (k : Fin r) : d i k = a i k := by
      have h : (fun t => d i t * l t) = (fun t => a i t * l t) := by
        apply hb
        intro j
        calc
          (∑ t, b j t * (d i t * l t)) = ∑ t, d i t * e j t := by
            apply Finset.sum_congr rfl
            intro t _
            rw [he]
            ring
          _ = ∑ t, a i t * (l t * b j t) := hd0 i j
          _ = ∑ t, b j t * (a i t * l t) := by
            apply Finset.sum_congr rfl
            intro t _
            ring
      exact mul_right_cancel₀ (hl k) (congrFun h k)
    have hx (i : Fin n) (k : Fin r) :
        x i k = a i k / (c * w k + l k) := by
      have h : (fun t => x i t * (c * w t + l t)) = a i := by
        apply hb
        intro j
        calc
          (∑ t, b j t * (x i t * (c * w t + l t))) =
              ∑ t, x i t * g j t := by
            apply Finset.sum_congr rfl
            intro t _
            rw [hg]
            ring
          _ = ∑ t, a i t * b j t := by
            simpa only [hs, zero_mul, Finset.sum_const_zero, zero_add] using hx0 i j
          _ = ∑ t, b j t * a i t := by
            apply Finset.sum_congr rfl
            intro t _
            exact mul_comm _ _
      exact (eq_div_iff (hz k)).mpr (congrFun h k)
    refine ⟨he, hf, hg, hd, hs, hx, ?_⟩
    intro i
    simpa only [hx] using hzu i
  · rintro ⟨he, hf, hg, hd, hs, hx, hzu⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, hs, ?_⟩
    · intro i j
      simp only [he]
    · intro i j
      apply Finset.sum_congr rfl
      intro k _
      rw [hf, ← mul_assoc, div_mul_cancel₀ _ (hw k)]
    · intro j k
      rw [hg, hf, he]
      ring
    · intro i j
      simp only [hd, he]
    · intro i j
      simp only [hs, zero_mul, Finset.sum_const_zero, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      rw [hx, hg, ← mul_assoc, div_mul_cancel₀ _ (hz k)]
    · intro i
      simpa only [hx] using hzu i

end SliceALS
