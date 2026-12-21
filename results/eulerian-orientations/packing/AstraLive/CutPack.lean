import AstraLive.Grid

open Real Filter
namespace PortScale

def tenth (n : ℕ) := Nat.findGreatest (fun i => i^10 ≤ n) n

private theorem root_lower {k n : ℕ} (hk : k^10 ≤ n) : k ≤ tenth n :=
  Nat.le_findGreatest (P := fun i => i^10 ≤ n)
    ((Nat.le_self_pow (by decide : 10 ≠ 0) k).trans hk) hk

/-- The factor two in the upper bracket for the grid leaves room both
for rounding the logarithmic cap and for the next paired interval. -/
theorem packing_cuts :
    Tendsto (fun n : ℕ => (tenth n : ℝ)) atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, (⌈(log n)^2⌉₊ : ℕ) ≤ base n ∧
      (base n)^2 ≤ tenth n / 2 + 1 ∧ tenth n / 2 + 1 ≤ (base n)^10 := by
  constructor
  · have h : Tendsto tenth atTop atTop := by
      apply tendsto_atTop.2
      intro k
      exact (eventually_ge_atTop (k^10)).mono fun _ hn => root_lower hn
    exact tendsto_natCast_atTop_atTop.comp h
  have hlog := (isLittleO_pow_log_id_atTop (n := 200)).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (512^100 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog] with n hn hl
  have hx : 512 ≤ base n := Nat.le_findGreatest (P := fun i => i^100 ≤ n)
    ((Nat.le_self_pow (by decide : 100 ≠ 0) 512).trans hn) hn
  have xp : 0 < base n := by omega
  have hu := upper n hx
  refine ⟨Nat.ceil_le.mpr ?_, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (sq_nonneg _) (Nat.cast_nonneg _) (by decide : 100 ≠ 0)).mp
    rw [← pow_mul]
    have hb : (n : ℝ) ≤ 2 * (base n : ℝ)^100 := by exact_mod_cast hu
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hl
    exact (le_abs_self _).trans (hl.trans (by linarith only [hb]))
  · have hlow : base n ^ 10 ≤ tenth n := root_lower (by rw [← pow_mul]; exact (bracket n).1)
    have h2 : 2 * base n ^ 2 ≤ base n ^ 10 := by
      calc
        _ ≤ base n * base n ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = base n ^ 3 := by rw [← pow_succ']
        _ ≤ _ := Nat.pow_le_pow_right xp (by decide)
    omega
  · have ht : tenth n ^ 10 ≤ n :=
      Nat.findGreatest_spec (P := fun i => i^10 ≤ n) (Nat.zero_le n) (by simp)
    have hu' : tenth n < 2 * base n ^ 10 := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 10 ≠ 0)).mp
      rw [mul_pow, ← pow_mul]
      exact (ht.trans hu).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 2^10) (pow_pos xp _))
    omega

end PortScale
