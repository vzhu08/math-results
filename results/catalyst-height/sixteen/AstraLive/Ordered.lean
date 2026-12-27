import AstraLive.Site

namespace CatalystHeight

private theorem unit_factors (x y : ℤ) (h : |x*y| = 1) : |x| = 1 ∧ |y| = 1 := by
  rw [abs_mul] at h
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hp : 1 ≤ |x| := by
    by_contra! hn
    rw [show |x| = 0 by omega, zero_mul] at h
    omega
  have hq : 1 ≤ |y| := by
    by_contra! hn
    rw [show |y| = 0 by omega, mul_zero] at h
    omega
  have h1 := mul_le_mul_of_nonneg_left hq hx
  have h2 := mul_le_mul_of_nonneg_right hp hy
  rw [mul_one,h] at h1
  rw [one_mul,h] at h2
  exact ⟨le_antisymm h1 hp, le_antisymm h2 hq⟩

private theorem tied (x y z w : ℤ) (hu : |y| = |x|) (hv : |z| ≤ |w|)
    (hd : |x*w-y*z| = 1) : |x| = 1 ∧ |z|+1 ≤ |w| := by
  rcases abs_eq_abs.mp hu with he | he
  · rw [he,← mul_sub] at hd
    obtain ⟨h,k⟩ := unit_factors _ _ hd
    refine ⟨h,?_⟩
    by_contra! hn
    rcases abs_eq_abs.mp (show |z| = |w| by omega) with e | e <;>
      rw [e] at k <;> rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp k with hh | hh <;> omega
  · rw [he,neg_mul,sub_neg_eq_add,← mul_add] at hd
    obtain ⟨h,k⟩ := unit_factors _ _ hd
    refine ⟨h,?_⟩
    by_contra! hn
    rcases abs_eq_abs.mp (show |z| = |w| by omega) with e | e <;>
      rw [e] at k <;> rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp k with hh | hh <;> omega

/-- The first index maximizes the absolute first-column coordinate,
breaking ties by minimizing the absolute second-column coordinate. -/
structure Ordered (u v : Fin 2 → ℤ) where
  i : Fin 2
  j : Fin 2
  ord : |u j| ≤ |u i|
  tie : |u j| = |u i| → |v i| ≤ |v j|
  det : |u i * v j - u j * v i| = 1

def orderFrame (u v : Fin 2 → ℤ) (h : |u 0 * v 1 - u 1 * v 0| = 1) : Ordered u v := by
  by_cases hp : |u 1| ≤ |u 0| ∧ (|u 1| = |u 0| → |v 0| ≤ |v 1|)
  · exact ⟨0,1,hp.1,hp.2,h⟩
  · exact ⟨1,0,by omega,by omega,by rw [abs_sub_comm]; exact h⟩

def Ordered.site {u v : Fin 2 → ℤ} (a : Ordered u v) : Site where
  p := |u a.i|
  q := |u a.j|
  r := |v a.i|
  s := |v a.j|
  hp := by
    by_cases he : |u a.j| = |u a.i|
    · exact (tied _ _ _ _ he (a.tie he) a.det).1.ge
    have := a.ord
    have := abs_nonneg (u a.j)
    omega
  hq := abs_nonneg _
  hr := abs_nonneg _
  hs := abs_nonneg _
  ord := a.ord
  tie := fun he => tied _ _ _ _ he (a.tie he) a.det

end CatalystHeight
