import AstraLive.Symmetric

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

theorem squares (B : Values) (z : ℝ → ℝ) :
    (opposite B z).card ≤ (parallel B z).card := by
  let D := B.image (shift z)
  let C := D ∪ D.image Neg.neg
  let F (x : ℝ) := B.filter fun b => shift z b = x
  have covers (x) (hx : x ∈ B) : shift z x ∈ C :=
    mem_union_left _ (mem_image_of_mem _ hx)
  have eq (f : ℝ → ℝ) :
      ((B ×ˢ B).filter (fun t => shift z t.1 = f (shift z t.2))).card =
      ∑ x ∈ C, (F (f x)).card * (F x).card := by
    rw [card_filter,sum_product,sum_comm]
    apply Eq.symm
    rw [← sum_fiberwise_of_maps_to covers
      (fun y => ∑ x ∈ B, if shift z x = f (shift z y) then 1 else 0)]
    apply sum_congr rfl
    intro x hx
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2,← card_filter]
  have inv (x) (hx : x ∈ C) : -x ∈ C := by
    rcases mem_union.mp hx with h|h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    simpa only [neg_neg] using (show t ∈ C from mem_union_left (D.image Neg.neg) ht)
  have image : C.image Neg.neg = C := by
    apply Finset.Subset.antisymm (image_subset_iff.mpr inv)
    exact fun x hx => mem_image.mpr ⟨-x,inv x hx,neg_neg x⟩
  have sym : ∑ x ∈ C, (F (-x)).card * (F (-x)).card =
      ∑ x ∈ C, (F x).card * (F x).card := by
    have e := sum_image (f := fun x => (F x).card * (F x).card)
      (s := C) (g := Neg.neg) (fun _ _ _ _ e => neg_injective e)
    rw [image] at e
    exact e.symm
  have t : (∑ x ∈ C, 2*((F (-x)).card * (F x).card)) ≤
      ∑ x ∈ C, ((F (-x)).card * (F (-x)).card + (F x).card * (F x).card) := by
    apply sum_le_sum
    intro x _
    nlinarith [sq_nonneg (((F (-x)).card : ℤ) - (F x).card)]
  rw [← mul_sum,sum_add_distrib,sym] at t
  rw [opposite,parallel,eq Neg.neg,eq (fun x => x)]
  omega

theorem charge {S B : Values} {z : ℝ → ℝ} (hz : ∀ x ∈ B, z x ∈ S) :
    2*(plus S B).card + 2*(opposite B z).card ≤
      2*(S.card*B.card) + (repeated S B).card + 2*B.card := by
  have sub : opposite B z ⊆ repeated S B ∪ B.image (fun x => (x,x)) := by
    rintro ⟨x,y⟩ he
    obtain ⟨hm,h⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    by_cases eq : x = y
    · exact mem_union_right _ (mem_image.mpr ⟨x,hx,Prod.ext rfl eq⟩)
    apply mem_union_left
    refine mem_filter.mpr ⟨hm,eq,mem_image.mpr ⟨(z x,z y),
      mem_product.mpr ⟨hz _ hx,hz _ hy⟩,?_⟩⟩
    change x-z x = -(y-z y) at h
    change z x + z y = x+y
    linarith
  have up := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_image_le (f := fun x : ℝ => (x,x)) (s := B)) _)
  have hs := squares B z
  have hl := mixed_loss hz
  omega

theorem cost_le (r : ℕ) : r ≤ cost r := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem root {r C k : ℕ} (h : k^2 ≤ C*r^3) : k ≤ (C+1)*cost r := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  have e : C ≤ (C+1)^2 := by nlinarith
  calc
    _ ≤ C*r^3 := h
    _ = C * (r^2*r) := by ring
    _ ≤ (C+1)^2 * (r^2 * (r.sqrt+1)^2) :=
      Nat.mul_le_mul e (Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' r).le)
    _ = _ := by unfold cost; ring

end
end FibSums.Charge
