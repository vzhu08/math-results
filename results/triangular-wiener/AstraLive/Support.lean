import AstraLive.Path
import AstraLive.Disk

/-! An elementary supporting-slope argument. It does not differentiate a
square root at a boundary point. -/
noncomputable section
open Finset
namespace Wiener
variable {n : ℕ} {A : ℝ} {t d u v x y : Vec n}

lemma lin_blend (d x y : Vec n) (s : ℝ) :
    lin d (blend s x y) = (1-s)*lin d x + s*lin d y := by
  simp only [lin, blend, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intros; ring

lemma path_blend (d v : Vec n) (s : ℝ) :
    path (blend s d v) = (1-s)^2 * path d + s*(1-s) * lin d v + s^2 * path v := by
  rw [lin_edges]
  simp only [path, blend, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intros; ring

theorem first_order (h : disks t d) (ht : ∑ i, t i = A) (hp : 0 < path d)
    (hm : ∀ u v : Vec n, disks u v → ∑ i, u i = A → path v ≤ path d)
    (hu : disks u v) (he : ∑ i, u i = A) : lin d v ≤ lin d d := by
  rw [lin_self]
  by_contra! hl
  have hq : 0 < lin d v := by linarith
  let s := 1 - 2 * path d / lin d v
  have hs : 0 < s := sub_pos.mpr ((div_lt_one hq).mpr hl)
  have he' : s ≤ 1 := sub_le_self _ (by positivity)
  have hw : ∑ i, blend s t u i = A := by rw [sum_blend, ht, he]; ring
  have hmax := hm _ _ (h.blend_ok hu hs.le he') hw
  have hid : (1-s)*lin d v = 2 * path d := by
    dsimp [s]; rw [sub_sub_cancel, div_mul_cancel₀ _ hq.ne']
  have hv : 0 ≤ path v :=
    sum_nonneg fun i _ => mul_nonneg (hu i.castSucc).2.1 (hu i.succ).2.1
  rw [path_blend, mul_assoc s (1-s), hid] at hmax
  linarith only [hmax, mul_pos (sq_pos_of_pos hs) hp, mul_nonneg (sq_nonneg s) hv]

private lemma slopes (h : ∀ u v : Vec n, disks u v → ∑ i, u i = A → lin d v ≤ lin d d)
    (hu : disks u v) (hx : disks x y) (hu' : ∑ i, u i < A) (hx' : A < ∑ i, x i) :
    (lin d v - lin d d) / (A - ∑ i, u i) ≤ (lin d d - lin d y) / ((∑ i, x i) - A) := by
  let U := ∑ i, u i
  let X := ∑ i, x i
  have hz : 0 < X - U := sub_pos.mpr (hu'.trans hx')
  let s := (A-U)/(X-U)
  have hs : 0 ≤ s := div_nonneg (sub_pos.mpr hu').le hz.le
  have he : s ≤ 1 := (div_le_one hz).mpr (sub_le_sub_right hx'.le _)
  have heq : s*(X-U) = A-U := div_mul_cancel₀ _ hz.ne'
  have ht : ∑ i, blend s u x i = A := by
    rw [sum_blend]
    change (1-s)*U + s*X = A
    linarith only [heq]
  have hl := h _ _ (hu.blend_ok hx hs he) ht
  rw [lin_blend] at hl
  rw [div_le_div_iff₀ (sub_pos.mpr hu') (sub_pos.mpr hx')]
  change (lin d v - lin d d) * (X-A) ≤ (lin d d - lin d y) * (A-U)
  linarith only [mul_le_mul_of_nonneg_right hl hz.le,
    congrArg (fun z : ℝ => z * (lin d y - lin d v)) heq]

theorem support (ha : 0 < A) (hb : A < (n : ℝ)+1) (hd : disks t d)
    (h : ∀ u v : Vec n, disks u v → ∑ i, u i = A → lin d v ≤ lin d d) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ u v : Vec n, disks u v →
      lin d v + l*((∑ i, u i)-A) ≤ lin d d := by
  let S := {z : ℝ | ∃ u v : Vec n, disks u v ∧ ∑ i, u i < A ∧
    z = (lin d v - lin d d)/(A-∑ i, u i)}
  have hz : (0 : ℝ) ∈ S := by
    refine ⟨0, d, fun i => ⟨le_rfl, (hd i).2.1, ?_⟩, by simpa using ha, by simp⟩
    simp only [Pi.zero_apply]
    nlinarith [(hd i).2.2, sq_nonneg (t i)]
  have hne : S.Nonempty := ⟨0,hz⟩
  have up (x y : Vec n) (hx : disks x y) (hx' : A < ∑ i, x i) :
      (lin d d - lin d y) / ((∑ i, x i)-A) ∈ upperBounds S := by
    rintro _ ⟨u,v,hu,hu',rfl⟩
    exact slopes h hu hx hu' hx'
  have hbdd : BddAbove S :=
    ⟨_, up 1 0 (by intro i; simp) (by simpa [V] using hb)⟩
  refine ⟨sSup S, le_csSup hbdd hz, ?_⟩
  intro u v hu
  rcases lt_trichotomy (∑ i, u i) A with hs | hs | hs
  · have hz' : (lin d v - lin d d)/(A-∑ i, u i) ∈ S := ⟨u, v, hu, hs, rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr hs)).mp (le_csSup hbdd hz')]
  · simpa [hs] using h u v hu hs
  · linarith only [(le_div_iff₀ (sub_pos.mpr hs)).mp (csSup_le hne (up u v hu hs))]

end Wiener
