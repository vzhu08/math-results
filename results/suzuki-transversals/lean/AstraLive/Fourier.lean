import AstraLive.Characters

open Finset
open scoped Classical
noncomputable section
namespace SuzukiTransversal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

def transform (m : ℕ) (k : F) (w : F × F → ℝ) (x : F) : ℝ :=
  ∑ y, ch m k y * w (x,y)

private theorem energy_line (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) (w : F → ℝ) :
    (∑ k : F, (∑ y, ch m k y * w y)^2) =
      (Fintype.card F : ℝ) * ∑ y, w y ^ 2 := by
  calc
    _ = ∑ k : F, ∑ y, ∑ z, ch m k y * ch m k z * (w y * w z) := by
      apply sum_congr rfl
      intro k _
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      simp only [← sum_mul, dual_orthog m hq, ite_mul, zero_mul]
      rw [Fintype.sum_ite_eq]
      ring

theorem energy (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) (w : F × F → ℝ) :
    (∑ k, ∑ x, (transform m k w x)^2) =
      (Fintype.card F : ℝ) * ∑ u, w u ^ 2 := by
  rw [sum_comm, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun x _ => energy_line m hq (fun y => w (x,y))

private theorem shift_ch (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1))
    (k a : F) (w : F → ℝ) :
    (∑ y, ch m k y * w (y+a)) = ch m k a * ∑ y, ch m k y * w y := by
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun y => ch m k y * w (y+a)), mul_sum]
  refine sum_congr rfl ?_
  intro y _
  change ch m k (y+a) * w (y+a+a) = _
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ch_add m hq]
  ring

theorem transform_graph (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1))
    (c k : F) (w : F × F → ℝ) :
    transform m k (graphOp (2^(m+1)) c w) =
    modeOp (2^(m+1)) c (ch m k) (transform m k w) := by
  funext x
  unfold transform graphOp modeOp
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t _
  simp only [nbr, mul_add, sum_add_distrib]
  rw [shift_ch m hq k (shift (2^(m+1)) c x t) (fun y => w (x+t,y)),
    shift_ch m hq k (shift (2^(m+1)) (c+1) x t) (fun y => w (x+t,y))]
  simp only [add_mul, mul_sum, sum_add_distrib]

omit [CharP F 2] in
theorem trivial_mode (m : ℕ) (c : F) (g : F → ℝ) (hg : ∑ x, g x = 0) (x : F) :
    modeOp (2^(m+1)) c (ch m 0) g x = -2 * g x := by
  unfold modeOp
  have h : (∑ t : F, g (x+t)) = 0 := (Equiv.sum_comp (Equiv.addLeft x) g).trans hg
  simp only [ch_trivial, ← mul_sum, sum_erase_eq_sub (mem_univ (0 : F)), h, add_zero]
  ring

omit [CharP F 2] in
theorem trivial_transform (m : ℕ) (w : F × F → ℝ) (hw : ∑ u, w u = 0) :
    ∑ x, transform m 0 w x = 0 := by
  rw [Fintype.sum_prod_type] at hw
  simpa only [transform, ch_trivial, one_mul] using hw

end SuzukiTransversal
