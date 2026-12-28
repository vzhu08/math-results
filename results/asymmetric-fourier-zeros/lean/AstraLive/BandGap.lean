import AstraLive.BandKernel
open Finset
noncomputable section
namespace AsymmetricFourier.BandAux

-- Positive and negative differences are each charged to a telescoping sum.
def tail (δ : ℝ) (m : ℕ) := (1 / δ^2) / (2 * (2 * (m : ℝ) + 1))

lemma charge {δ r f : ℝ} (hδ : 1 < δ) (m : ℕ) (hr : ((m : ℝ)+1)*δ ≤ r)
    (hf : 0 ≤ f) (h : (4*r^2-1)*f ≤ 1) : f ≤ tail δ m - tail δ (m+1) := by
  have hd : 0 < δ := by linarith
  have hsq : ((m : ℝ) + 1)^2*δ^2 ≤ r^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hr _
  have hden : δ^2 * ((2 * (m : ℝ)+1) * (2 * (m : ℝ)+3)) ≤ 4*r^2-1 := by
    nlinarith [show 1 ≤ δ^2 by nlinarith]
  calc
    _ ≤ 1 / (δ^2 * ((2 * (m : ℝ)+1) * (2 * (m : ℝ)+3))) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hden hf).trans h
    _ = _ := by
      unfold tail
      push_cast
      field_simp
      ring

variable {ι : Type}

lemma one_side {δ : ℝ} (hδ : 1 < δ) (r f : ι → ℝ)
    (hs : ∀ x y, x ≠ y → δ ≤ |r x - r y|)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, (4*(r x)^2-1)*f x ≤ 1)
    (S : Finset ι) (m : ℕ) (hm : ∀ x ∈ S, ((m : ℝ)+1)*δ ≤ r x) :
    ∑ x ∈ S, f x ≤ tail δ m := by
  classical
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨x, hx, hmin⟩ := S.exists_min_image r he
      have hnext (y : ι) (hy : y ∈ S.erase x) : (↑(m+1 : ℕ)+1)*δ ≤ r y := by
        obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
        have H := hs y x hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin y hy))] at H
        push_cast
        linarith [hm x hx]
      have H := ih _ (Finset.erase_ssubset hx) (m+1) hnext
      rw [← Finset.add_sum_erase S f hx]
      linarith [charge hδ m (hm x hx) (hn x) (hb x)]
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    unfold tail
    positivity

variable [Fintype ι] [DecidableEq ι]

def off (u : ι → ℝ) (x y : ι) : ℂ := if x = y then 0 else kernel (u x - u y)

lemma column {δ : ℝ} (hδ : 1 < δ) (u : ι → ℝ)
    (hs : ∀ x y, x ≠ y → δ ≤ |u x - u y|) (y : ι) :
    ∑ x, ‖off u x y‖ ≤ 1 / δ^2 := by
  let S := (univ : Finset ι).erase y
  let f (x : ι) := ‖kernel (u x - u y)‖
  have hsum : ∑ x, ‖off u x y‖ = ∑ x ∈ S, f x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    simp only [off, ite_true, norm_zero, zero_add]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [f, (Finset.mem_erase.mp hx).1, ite_false]
  have hpos : ∑ x ∈ S with u y ≤ u x, f x ≤ tail δ 0 := by
    apply one_side hδ (fun x => u x - u y) f _ (fun _ => norm_nonneg _)
      (fun x => kernel_bound (u x - u y)) _ 0
    · intro x hx
      obtain ⟨hxy, hx⟩ := Finset.mem_filter.mp hx
      have H := hs x y (Finset.mem_erase.mp hxy).1
      rw [abs_of_nonneg (sub_nonneg.mpr hx)] at H
      simpa using H
    intro x z hxz
    simpa only [sub_sub_sub_cancel_right] using hs x z hxz
  have hneg : ∑ x ∈ S with ¬ u y ≤ u x, f x ≤ tail δ 0 := by
    apply one_side hδ (fun x => u y - u x) f _ (fun _ => norm_nonneg _)
      (fun x => by rw [sub_sq_comm]; exact kernel_bound (u x - u y)) _ 0
    · intro x hx
      obtain ⟨hxy, hx⟩ := Finset.mem_filter.mp hx
      have H := hs y x (Finset.mem_erase.mp hxy).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))] at H
      simpa using H
    intro x z hxz
    rw [sub_sub_sub_cancel_left]
    exact hs z x hxz.symm
  rw [hsum, ← S.sum_filter_add_sum_filter_not (fun x => u y ≤ u x)]
  apply (add_le_add hpos hneg).trans_eq
  unfold tail
  push_cast
  ring


def gram (u : ι → ℝ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun v x := ∑ y, kernel (u x - u y) * v y
  map_add' v w := by
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

lemma gram_split (u : ι → ℝ) (v : ι → ℂ) (x : ι) :
    gram u v x = v x + ∑ y, off u x y * v y := by
  have h (y : ι) :
      kernel (u x - u y) * v y = (if x = y then v y else 0) + off u x y * v y := by
    by_cases hy : x = y
    · simp [hy, off, kernel_zero]
    simp [hy, off]
  change ∑ y, kernel (u x - u y) * v y = _
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

lemma gram_bound {δ : ℝ} (hδ : 1 < δ) (u : ι → ℝ)
    (hs : ∀ x y, x ≠ y → δ ≤ |u x - u y|) (v : ι → ℂ) :
    (1 - 1 / δ^2) * ∑ x, ‖v x‖ ≤ ∑ x, ‖gram u v x‖ := by
  have hrow (x : ι) : ‖v x‖ ≤ ‖gram u v x‖ + ∑ y, ‖off u x y‖ * ‖v y‖ := by
    have he : v x = gram u v x - ∑ y, off u x y * v y := by
      rw [gram_split, add_sub_cancel_right]
    have hn := norm_sub_le (gram u v x) (∑ y, off u x y * v y)
    rw [← he] at hn
    exact hn.trans (add_le_add le_rfl ((norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ => norm_mul _ _)))
  have hsum := Finset.sum_le_sum (s := univ) (fun x _ => hrow x)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun x y => ‖off u x y‖ * ‖v y‖)] at hsum
  have hcol : (∑ y, ∑ x, ‖off u x y‖ * ‖v y‖) ≤ (1 / δ^2) * ∑ y, ‖v y‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (column hδ u hs y) (norm_nonneg _)
  linarith

lemma gap_pos {δ : ℝ} (hδ : 1 < δ) : 0 < 1 - 1 / δ^2 := by
  have hd : 0 < δ := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))

lemma solve {δ : ℝ} (hδ : 1 < δ) (u : ι → ℝ)
    (hs : ∀ x y, x ≠ y → δ ≤ |u x - u y|) (a : ι) :
    ∃ v : ι → ℂ, (∑ y, ‖v y‖) ≤ 1 / (1 - 1 / δ^2) ∧
      ∀ x, (∑ y, kernel (u x - u y) * v y) = if x = a then 1 else 0 := by
  have hinj : Function.Injective (gram u) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h := gram_bound hδ u hs v
    rw [hv] at h
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero] at h
    have hs' := nonpos_of_mul_nonpos_right h (gap_pos hδ)
    funext x
    have hle := Finset.single_le_sum (f := fun y => ‖v y‖) (fun y _ => norm_nonneg _)
      (Finset.mem_univ x)
    exact norm_eq_zero.mp (le_antisymm (hle.trans hs') (norm_nonneg _))
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj
    (fun x => if x = a then (1 : ℂ) else 0)
  refine ⟨v, ?_, fun x => congrFun hv x⟩
  have h := gram_bound hδ u hs v
  rw [hv] at h
  rw [le_div_iff₀ (gap_pos hδ), mul_comm]
  simpa [apply_ite norm] using h

end AsymmetricFourier.BandAux
