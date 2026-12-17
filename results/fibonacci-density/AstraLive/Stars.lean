import AstraLive.Counting
import AstraLive.Sums

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

abbrev Tag := Finset ℕ

def star (D : Values) (f : ℝ → Tag) (i : ℕ) := D.filter fun x => i ∈ f x
def missed (D : Values) (f : ℝ → Tag) (i : ℕ) := D.filter fun x => i ∉ f x
def paths (D : Values) (f : ℝ → Tag) := (D ×ˢ D).filter fun t => Disjoint (f t.1) (f t.2)
def row (D : Values) (f : ℝ → Tag) (x : ℝ) := D.filter fun y => Disjoint (f x) (f y)

variable {I : Tag} {D : Values} {f : ℝ → Tag}

private theorem row_lb (x : ℝ) (h : (f x).card = 2)
    {T : Values} (ht : T ⊆ D) (C : ℕ) (hm : ∀ i ∈ f x, (star T f i).card ≤ C) :
    T.card - 2*C ≤ (row D f x).card := by
  have hs : T ⊆ row D f x ∪ (f x).biUnion (star T f) := by
    intro y hy
    by_cases hh : Disjoint (f x) (f y)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht hy,hh⟩)
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,hj⟩⟩)
  have he : ((f x).biUnion (star T f)).card ≤ 2*C := by
    apply card_biUnion_le.trans
    exact (sum_le_sum hm).trans_eq (by rw [sum_const,h,smul_eq_mul])
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

private theorem unique_hit (hinj : Set.InjOn f ↑D) (hs : ∀ x ∈ D, (f x).card = 2)
    {i j : ℕ} (hne : i ≠ j) : (star (star D f i) f j).card ≤ 1 := by
  have eq (x : ℝ) (hx : x ∈ star (star D f i) f j) : f x = {i,j} := by
    obtain ⟨hm,hj⟩ := mem_filter.mp hx
    obtain ⟨hd,hi⟩ := mem_filter.mp hm
    apply Eq.symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩) (by simp [hs x hd,hne])
  exact card_le_one_iff.mpr fun {x y} hx hy =>
    hinj (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp (mem_filter.mp hy).1).1
      ((eq x hx).trans (eq y hy).symm)

theorem best_star (ne : I.Nonempty) (inside : ∀ x ∈ D, f x ⊆ I)
    (hs : ∀ x ∈ D, (f x).card = 2) (hinj : Set.InjOn f ↑D) :
    ∃ i ∈ I, (missed D f i).card^2 ≤ 8*(paths D f).card + 256 := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image I (fun j => (star D f j).card) ne
  let h := (star D f i).card
  have hle : h ≤ D.card := card_filter_le _ _
  have hm : (missed D f i).card = D.card - h := by
    have he : h + (missed D f i).card = D.card := card_filter_add_card_filter_not _
    omega
  have he : (paths D f).card = ∑ x ∈ D, (row D f x).card := by
    simp only [paths,row,card_filter,sum_product]
  have hd : D.card * (D.card - 2*h) ≤ (paths D f).card := by
    rw [he,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    exact row_lb x (hs x hx) (Subset.refl _) h (fun j hj => hmax _ (inside _ hx hj))
  have hz : (D.card-h)*(h-2) ≤ (paths D f).card := by
    rw [he,← hm,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun x => i ∉ f x) D))
    apply sum_le_sum
    intro x hx
    obtain ⟨hd',hi'⟩ := mem_filter.mp hx
    have ht := row_lb x (hs x hd') (show star D f i ⊆ D from filter_subset _ _) 1
      (fun j hj => unique_hit hinj hs (fun e => hi' (e.symm ▸ hj)))
    exact ht
  exact ⟨i,hi,by rw [hm]; exact FibSums.star_deficit _ _ _ hle hz (by omega)⟩

end
end FibSums.Charge
