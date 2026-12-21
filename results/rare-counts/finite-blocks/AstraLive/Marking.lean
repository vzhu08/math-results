import AstraLive.ProductModel

open Finset
namespace ReadK

/-- Summing over all choices inside K leaves just the unmarked factors outside. -/
private theorem sum_choices {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (K : Finset I) :
    (∑ S ∈ K.powerset, (∏ i ∈ S, a i) * ∏ i ∈ univ \ S, (1 - a i)) =
      ∏ i ∈ univ \ K, (1 - a i) := by
  calc
    _ = (∏ i ∈ K, (a i + (1 - a i))) * ∏ i ∈ univ \ K, (1 - a i) := by
      rw [prod_add,sum_mul]
      apply sum_congr rfl
      intro S hS
      have sub := mem_powerset.mp hS
      have hd : Disjoint (K \ S) (univ \ K) :=
        disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1
      have he : univ \ S = (K \ S) ∪ (univ \ K) := by
        ext i
        by_cases h : i ∈ K
        · simp [h]
        · simp [h,show i ∉ S from fun hs => h (sub hs)]
      rw [he,prod_union hd,mul_assoc]
    _ = _ := by simp

variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]

theorem marks [DecidableEq I] (B : I → Finset J) (f : I → (J → A) → ℝ)
    (hf : ∀ i, Local (B i) (f i)) (hi : ∀ i x, f i x = 0 ∨ f i x = 1)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ w : Finset I → (J → A) → ℝ, w ∅ = pgf f z ∧
      (∀ S x, 0 ≤ w S x) ∧
      (∀ i x, (∑ S ∈ (univ : Finset I).powerset with i ∈ S, w S x) ≤ f i x) ∧
      ∀ j : J, Local (univ.erase j) (fun x => ∑ S ∈ (users B j).powerset, w S x) := by
  let a := fun (x : J → A) i => (1-z) * f i x
  let w := fun (S : Finset I) (x : J → A) =>
    (∏ i ∈ S, a x i) * ∏ i ∈ univ \ S, (1 - a x i)
  have hw (S : Finset I) (x : J → A) : 0 ≤ w S x := by
    apply mul_nonneg
    · apply prod_nonneg
      intro i _
      exact mul_nonneg (sub_nonneg.mpr hz') (by rcases hi i x with h | h <;> simp [h])
    · apply prod_nonneg
      intro i _
      rcases hi i x with h | h <;> simp [a,h,hz]
  refine ⟨w,?_,hw,?_,?_⟩
  · funext x
    simp [w,a,pgf]
  · intro i x
    rcases hi i x with h | h
    · rw [h]
      apply le_of_eq
      apply sum_eq_zero
      intro S hS
      have hp : (∏ j ∈ S, a x j) = 0 :=
        prod_eq_zero (mem_filter.mp hS).2 (by simp [a,h])
      exact mul_eq_zero_of_left hp _
    · rw [h]
      have ht : (∑ S ∈ (univ : Finset I).powerset, w S x) = 1 := by
        simpa [w] using sum_choices (a x) univ
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun S _ _ => hw S x)).trans ht.le
  · intro j x y h
    dsimp only [w]
    rw [sum_choices,sum_choices]
    apply prod_congr rfl
    intro i hi'
    have hj : j ∉ B i := by
      simpa [users] using (mem_sdiff.mp hi').2
    have he : f i x = f i y := hf i x y fun k hk =>
      h k (mem_erase.mpr ⟨fun he => hj (he ▸ hk),mem_univ _⟩)
    simp only [a,he]

end ReadK
