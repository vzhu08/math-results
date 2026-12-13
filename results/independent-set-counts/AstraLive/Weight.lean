import AstraLive.Blocks
import AstraLive.Series

/-! The scalar estimate applied to actual transitions. -/

open Finset
namespace Spine.State

def mass (s : State) : ℚ := w^s.n * z^s.b / L s.p.1 s.p.2

variable {s : State}

theorem Valid.posL (h : s.Valid) : 0 < L s.p.1 s.p.2 := by
  have := h.pos
  unfold L
  positivity

theorem mass_nonneg (s : State) : 0 ≤ s.mass := by
  have hw := w_pos
  have hz := z_pos
  unfold mass L
  positivity

private theorem cancel {a b c d : ℚ} (hc : 0 < c) :
    a/c * (b*c/d) = a*b/d := by
  rw [← mul_div_assoc, mul_comm b c, ← mul_assoc, div_mul_cancel₀ _ hc.ne']

private theorem triple_eq (h : s.Valid) :
    s.triple.mass = s.mass * tripleRatio s.p.1 s.p.2 := by
  unfold mass tripleRatio
  rw [cancel h.posL]
  simp only [triple, bare, put, step, L, pow_zero, one_mul, Nat.add_zero]
  push_cast
  congr 1 <;> ring

private theorem single_eq (h : s.Valid) (i : ℕ) :
    (s.single i).mass = s.mass * singleRatio (i+1) s.p.1 s.p.2 := by
  unfold mass singleRatio
  rw [cancel h.posL]
  simp only [single, put, step, L]
  push_cast
  congr 1 <;> ring

private theorem other_eq (h : s.Valid) (i : ℕ) :
    (s.short i).mass + (s.long i).mass = s.mass * term (i+1) s.p.1 s.p.2 := by
  unfold term
  rw [mul_add s.mass]
  unfold mass
  rw [cancel h.posL, cancel h.posL]
  simp only [short, long, bare, put, step, L, pow_zero, one_mul, Nat.add_zero]
  push_cast
  congr 2 <;> ring

theorem contraction (h : s.Valid) (N : ℕ) :
    s.triple.mass + ∑ i ∈ range (4+N),
      ((s.single i).mass + ((s.short i).mass + (s.long i).mass)) ≤
      s.mass * (999/1000) := by
  have ht : 0 < (s.p.1 : ℚ) := by exact_mod_cast h.pos
  have he : (s.p.2 : ℚ) ≤ s.p.1 := by exact_mod_cast h.le
  have hl : (s.p.1 : ℚ) ≤ 2*s.p.2 := by exact_mod_cast h.lower
  have hb := mul_le_mul_of_nonneg_left (batch_bound ht he hl N) s.mass_nonneg
  rw [mul_add, mul_sum] at hb
  simp_rw [triple_eq h, single_eq h, other_eq h, ← mul_add s.mass]
  exact hb

theorem bare_le (h : s.Valid) : s.bare.mass ≤ w * s.mass := by
  have hw := w_pos
  have hz := z_pos
  have hl : L s.p.1 s.p.2 ≤ L s.bare.p.1 s.bare.p.2 := by
    simp only [bare, put, step, L, pow_zero, one_mul]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) s.p.1, Nat.cast_nonneg (α := ℚ) s.p.2]
  unfold mass
  rw [← mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) h.posL hl)
  simp only [bare, put, Nat.add_zero, zero_add, pow_succ]
  exact le_of_eq (by ring)

theorem stops_le (h : s.Valid) :
    s.mass + (s.bare.mass + s.bare.bare.mass) ≤ 4*s.mass := by
  have h1 := bare_le h
  have h2 := bare_le (h.put 0 0)
  change s.bare.bare.mass ≤ w*s.bare.mass at h2
  unfold w at h1 h2
  linarith only [h1, h2, s.mass_nonneg]

end Spine.State
