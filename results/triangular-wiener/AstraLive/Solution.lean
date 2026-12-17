import AstraLive.Bound
import AstraLive.Contact
import AstraLive.Witness

/-! The exact trace deficit is bounded below by a sum of squares.
This proves both optimality of the shift and uniqueness in the recurrence. -/
noncomputable section
open Finset
namespace Wiener
variable {n : ℕ} {A l : ℝ} {t d : Vec n}

lemma stationary.concave (h : stationary A t d l) (i : V n) : neighbors d i ≤ 2*d i := by
  obtain ⟨m,_,hm⟩ := exists_max_image univ d univ_nonempty
  have hm' (j : V n) := hm j (mem_univ j)
  have hb := (neighbors_bounds (fun j => (h.2.2 j).2.1.le) hm' m).2
  have hl : l ≤ 2*t m := by
    apply le_of_mul_le_mul_right _ (h.2.2 m).2.1
    rw [← (h.2.2 m).2.2]
    linarith only [mul_le_mul_of_nonneg_left hb (h.2.2 m).1.le]
  have ht : t m ≤ t i := by
    nlinarith [(h.1.2 i).2.2, (h.1.2 m).2.2, (h.2.2 i).1,
      (h.2.2 m).1, pow_le_pow_left₀ (h.2.2 i).2.1.le (hm' i) 2]
  apply le_of_mul_le_mul_left _ (h.2.2 i).1
  rw [(h.2.2 i).2.2]
  linarith only [mul_le_mul_of_nonneg_right (show l ≤ 2*t i by linarith) (h.2.2 i).2.1.le]

lemma stationary.gap (h : stationary A t d l) {X T : Mat n} (hx : admissible A X T) :
    2 * value X T + ∑ i, (l / t i) * (‖X i i‖ - t i)^2 ≤ 2 * path d := by
  have hd (i : V n) := (h.2.2 i).2.1
  have hb := quadratic_bound hx hd h.concave
  have hi (i : V n) :
      neighbors d i / d i * (1 - ‖X i i‖^2) + l / t i * (‖X i i‖ - t i)^2 =
        neighbors d i * d i + 2*l*(t i - ‖X i i‖) := by
    have hs : neighbors d i = l*d i/t i := by
      rw [eq_div_iff (h.2.2 i).1.ne', mul_comm]; exact (h.2.2 i).2.2
    rw [hs]
    field_simp [(hd i).ne', (h.2.2 i).1.ne']
    linear_combination -l * (h.1.2 i).2.2
  apply le_trans (add_le_add_left hb _)
  rw [← sum_add_distrib, sum_congr rfl (fun i _ => hi i), sum_add_distrib, ← mul_sum,
      sum_sub_distrib, h.1.1]
  have hs := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*l by linarith [h.2.1])
    (sub_nonpos.mpr (trace_le hx))
  exact (add_le_of_nonpos_right hs).trans_eq (lin_self d)

lemma stationary.best (h : stationary A t d l) : sharp n A (path d) := by
  refine ⟨⟨_,attain h.1⟩, ?_⟩
  intro X T hx
  have hs : 0 ≤ ∑ i, (l/t i) * (‖X i i‖ - t i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (div_pos h.2.1 (h.2.2 i).1).le (sq_nonneg _)
  linarith only [h.gap hx, hs]

lemma dominates {v : ℝ} (h : sharp n A v) {x y : Vec n} (hp : profile A x y) :
    path y ≤ v := (attain hp).2 ▸ h.2 _ _ (attain hp).1

lemma stationary.unique (h : stationary A t d l) {u v : Vec n} {m : ℝ}
    (k : stationary A u v m) : u = t ∧ v = d ∧ m = l := by
  have he := h.gap (attain k.1).1
  have hdiag (i : V n) : ‖model u v i i‖ = u i := by
    rw [model_diag, Complex.norm_real, Real.norm_of_nonneg (k.1.2 i).1]
  simp only [(attain k.1).2, hdiag] at he
  have h0 (i : V n) : 0 ≤ l/t i * (u i-t i)^2 :=
    mul_nonneg (div_pos h.2.1 (h.2.2 i).1).le (sq_nonneg _)
  have hz : ∑ i, l/t i * (u i-t i)^2 = 0 := le_antisymm
    (by linarith only [he, dominates k.best h.1]) (sum_nonneg fun i _ => h0 i)
  have hu : u = t := by
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ => h0 j).mp hz i (mem_univ i)
    have hi' := (mul_eq_zero.mp hi).resolve_left (div_pos h.2.1 (h.2.2 i).1).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi')
  subst u
  have hv : v = d := by
    funext i
    nlinarith [(k.1.2 i).2.2, (h.1.2 i).2.2, (k.2.2 i).2.1, (h.2.2 i).2.1]
  subst v
  exact ⟨rfl,rfl,mul_right_cancel₀ (h.2.2 0).2.1.ne'
    ((k.2.2 0).2.2.symm.trans (h.2.2 0).2.2)⟩

theorem recurrence (n : ℕ) (hn : 0 < n) (A : ℝ) (ha : 0 < A) (hb : A < (n : ℝ) + 1) :
    ∃ t d : Vec n, ∃ l : ℝ, stationary A t d l ∧ sharp n A (path d) ∧
      ∀ u v : Vec n, ∀ m : ℝ, stationary A u v m → u = t ∧ v = d ∧ m = l := by
  obtain ⟨t,d,l,h⟩ := stationary_exists hn ha hb
  exact ⟨t,d,l,h,h.best, fun _ _ _ => h.unique⟩

private lemma all_cases (n : ℕ) (A : ℝ) (ha : 0 ≤ A) (hb : A ≤ (n : ℝ) + 1) :
    ∃ t d : Vec n, profile A t d ∧ sharp n A (path d) := by
  rcases ha.eq_or_lt with h0 | ha
  · subst A
    have h : profile 0 (0 : Vec n) 1 := by simp [profile]
    exact ⟨0,1,h,⟨_,attain h⟩,fun _ _ hx => by simpa [path] using coarse hx⟩
  rcases hb.eq_or_lt with h1 | hb
  · subst A
    have h : profile ((n : ℝ)+1) (1 : Vec n) 0 := by simp [profile, V]
    exact ⟨1,0,h,⟨_,attain h⟩,fun _ _ hx => by simpa [path] using maximal_trace hx⟩
  cases n with
  | zero =>
    have h1 : A < 1 := by simpa using hb
    have h : profile A (fun _ : V 0 => A) (fun _ => Real.sqrt (1-A^2)) := by
      refine ⟨by simp [V], fun i => ⟨ha.le, Real.sqrt_nonneg _, ?_⟩⟩
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-A^2)]; ring
    exact ⟨_,_,h,⟨_,attain h⟩,fun _ _ hx => by simpa [path] using coarse hx⟩
  | succ n =>
    obtain ⟨t,d,l,h⟩ := stationary_exists (Nat.succ_pos n) ha hb
    exact ⟨t,d,h.1,h.best⟩

theorem optimal (n : ℕ) (A : ℝ) (ha : 0 ≤ A) (hb : A ≤ (n : ℝ) + 1) :
    ∃ t d : Vec n, profile A t d ∧ sharp n A (path d) ∧
      ∀ u v : Vec n, profile A u v → path v ≤ path d := by
  obtain ⟨t,d,h,k⟩ := all_cases n A ha hb
  exact ⟨t,d,h,k,fun _ _ => dominates k⟩

end Wiener
