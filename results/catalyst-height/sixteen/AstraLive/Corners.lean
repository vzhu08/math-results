import AstraLive.Ordered

namespace CatalystHeight

/-- Removing a positive integral scale can only decrease the magnitude. -/
theorem remove_scale {e t : ℤ} (he : 0 < e) (h : |e*t| ≤ 15) : |t| ≤ 15 := by
  rw [abs_mul,abs_of_pos he] at h
  exact (one_mul |t|).symm.le.trans ((mul_le_mul_of_nonneg_right
    (show 1 ≤ e by omega) (abs_nonneg t)).trans h)

theorem entry_bounds {x y z u v w : ℤ} (h : |27*x*y*z - 8*u*v*w| ≤ 15) :
    27*(|x| * |y| * |z|) - 15 ≤ 8*(|u| * |v| * |w|) ∧
    8*(|u| * |v| * |w|) ≤ 27*(|x| * |y| * |z|) + 15 := by
  have h1 := (abs_sub_abs_le_abs_sub (27*x*y*z) (8*u*v*w)).trans h
  rw [abs_sub_comm] at h
  have h2 := (abs_sub_abs_le_abs_sub (8*u*v*w) (27*x*y*z)).trans h
  simp only [abs_mul,show |(27 : ℤ)| = 27 by decide,show |(8 : ℤ)| = 8 by decide] at h1 h2
  constructor <;> linarith only [h1,h2]

/-- Eliminate the first-column product between neighboring tensor entries.
The determinant has magnitude one, so a complementary product remains. -/
theorem switch_bound {x y z w r s f g : ℤ}
    (hd : |x*w-y*z| = 1) (hf : |f| ≤ 15) (hg : |g| ≤ 15)
    (he : x*g-y*f = -8*(x*w-y*z)*r*s) : 8*(|r| * |s|) ≤ 15*(|x|+|y|) := by
  calc
    _ = |-8*(x*w-y*z)*r*s| := by
      rw [abs_mul, abs_mul, abs_mul, hd, show |(-8 : ℤ)| = 8 by decide]
      ring
    _ = |x*g-y*f| := by rw [he]
    _ ≤ |x*g| + |y*f| := abs_sub _ _
    _ = |x| * |g| + |y| * |f| := by rw [abs_mul,abs_mul]
    _ ≤ |x| * 15 + |y| * 15 :=
      add_le_add (mul_le_mul_of_nonneg_left hg (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hf (abs_nonneg _))
    _ = _ := by ring

theorem witness : ∃ (e : ℤ) (u v : Fin 3 → Fin 2 → ℤ), 0 < e ∧
    (∀ i, |u i 0 * v i 1 - u i 1 * v i 0| = 1) ∧
    ∀ a b c, |e * (27 * u 0 a * u 1 b * u 2 c - 8 * v 0 a * v 1 b * v 2 c)| ≤ 16 := by
  refine ⟨1, (fun _ i => if i = 0 then 1 else 0),
    (fun j i => if j = 0 ∧ i = 0 then 2 else 1), by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end CatalystHeight
