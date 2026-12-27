import AstraLive.Corners
import AstraLive.Arithmetic

namespace CatalystHeight

theorem lower (e : ℤ) (u v : Fin 3 → Fin 2 → ℤ) (he : 0 < e)
    (hdet : ∀ i, |u i 0 * v i 1 - u i 1 * v i 0| = 1)
    (h : ∀ a b c, |e * (27 * u 0 a * u 1 b * u 2 c - 8 * v 0 a * v 1 b * v 2 c)| ≤ 15) :
    False := by
  have H (a b c : Fin 2) := remove_scale he (h a b c)
  let a := orderFrame (u 0) (v 0) (hdet 0)
  let b := orderFrame (u 1) (v 1) (hdet 1)
  let c := orderFrame (u 2) (v 2) (hdet 2)
  have h0 := H a.i b.i c.i
  apply arithmetic_false a.site b.site c.site
  · exact (entry_bounds h0).1
  · exact (entry_bounds (H a.j b.j c.i)).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul a.ord b.ord (abs_nonneg _) (abs_nonneg _))
          (abs_nonneg _)) (by decide)) le_rfl)
  · exact (entry_bounds (H a.j b.i c.j)).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right a.ord (abs_nonneg _)) c.ord
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by decide)) le_rfl)
  · exact (entry_bounds (H a.i b.j c.j)).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left b.ord (abs_nonneg _)) c.ord
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by decide)) le_rfl)
  · exact switch_bound (r := v 1 b.i) (s := v 2 c.i) a.det h0 (H a.j b.i c.i) (by ring)
  · exact switch_bound (r := v 0 a.i) (s := v 2 c.i) b.det h0 (H a.i b.j c.i) (by ring)
  · exact switch_bound (r := v 0 a.i) (s := v 1 b.i) c.det h0 (H a.i b.i c.j) (by ring)

end CatalystHeight
