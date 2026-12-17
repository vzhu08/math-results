import AstraLive.Payment

namespace FibSums.Gap

open Finset Lacunary Charge
open scoped Classical
noncomputable section

def collisions {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℝ) :=
  (A ×ˢ A).filter fun e => e.1 ≠ e.2 ∧ f e.1 = f e.2

theorem twice {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℝ) :
    2*A.card ≤ 2*(A.image f).card + (collisions A f).card := by
  let C := collisions A f
  let g (e : α × α) := f e.1
  let F (x) := A.filter (fun a => f a = x)
  have hf : A.card = ∑ x ∈ A.image f, (F x).card :=
    card_eq_sum_card_fiberwise (fun _ ha => mem_image_of_mem f ha)
  have hg : C.card = ∑ x ∈ A.image f, (C.filter fun e => g e = x).card :=
    card_eq_sum_card_fiberwise (fun _ he => mem_image_of_mem f (mem_product.mp (mem_filter.mp he).1).1)
  change _ ≤ _ + C.card
  rw [hf,hg,mul_sum,mul_comm 2 (A.image f).card,← smul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  let H := C.filter fun e => g e = x
  let D := (F x).image fun a => (a,a)
  have sub : F x ×ˢ F x ⊆ H ∪ D := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    by_cases e : a = b
    · exact mem_union_right _ (mem_image.mpr ⟨a,ha,Prod.ext rfl e⟩)
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₃⟩,e,h₂.trans h₄.symm⟩,h₂⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at h
  have hd : D.card ≤ (F x).card := card_image_le
  change _ ≤ 2 + H.card
  by_cases hl : (F x).card ≤ 1
  · omega
  nlinarith

def nearPairs (I : Tag) (K : ℕ) :=
  (I ×ˢ I).filter fun t => t.2 < t.1+K ∧ t.1 < t.2+K

theorem near_count (I : Tag) (K : ℕ) : (nearPairs I K).card ≤ 2*K*I.card := by
  rw [nearPairs,card_filter,sum_product,mul_comm (2*K),← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [← card_filter]
  have hs : I.filter (fun j => j < i+K ∧ i < j+K) ⊆ Ico (i-K) (i+K) := by
    intro j hj
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨by omega,h₁⟩
  exact (card_le_card hs).trans (by rw [Nat.card_Ico]; omega)

variable {q : ℝ} {u : ℕ → ℝ}

theorem far_unique (p : Scale q) (h : Growth u q) (i j k l : ℕ)
    (a : i+p.K ≤ j ∨ j+p.K ≤ i) (b : k+p.K ≤ l ∨ l+p.K ≤ k)
    (e : u i - u j = u k - u l) : i = k ∧ j = l := by
  have hm := monotone p h
  have := p.gap
  rcases a with a|a <;> rcases b with b|b
  · exact label p h _ _ _ _ a b (Or.inr (by linarith))
  · linarith [hm (show i < j by omega),hm (show l < k by omega)]
  · linarith [hm (show j < i by omega),hm (show k < l by omega)]
  exact (label p h _ _ _ _ a b (Or.inr e)).symm

def dif (u : ℕ → ℝ) (e : ℕ × ℕ) := u e.1 - u e.2

theorem internal (p : Scale q) (hu : Growth u q) (I : Tag) :
    I.card^2 ≤ (diff (I.image u) (I.image u)).card + 2*p.K*I.card := by
  let D := (I ×ˢ I) \ nearPairs I p.K
  have far {x} (hx : x ∈ D) : x.1+p.K ≤ x.2 ∨ x.2+p.K ≤ x.1 := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    by_contra! e
    exact h' (mem_filter.mpr ⟨h,e.1,e.2⟩)
  have hi : D.card ≤ (diff (I.image u) (I.image u)).card := by
    apply card_le_card_of_injOn (dif u)
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_sdiff.mp hx).1
      exact mem_image.mpr ⟨(u x.1,u x.2),mem_product.mpr
        ⟨mem_image_of_mem u ha,mem_image_of_mem u hb⟩,rfl⟩
    intro x hx y hy e
    exact Prod.ext (far_unique p hu _ _ _ _ (far hx) (far hy) e).1
      (far_unique p hu _ _ _ _ (far hx) (far hy) e).2
  unfold D at hi
  rw [card_sdiff_of_subset (show nearPairs I p.K ⊆ I ×ˢ I from filter_subset _ _),card_product] at hi
  rw [sq]
  have := near_count I p.K
  omega

theorem multiplicity (p : Scale q) (h : Growth u q) (v : ℝ) (hv : v ≠ 0)
    (F : Finset (ℕ × ℕ)) (hf : ∀ r ∈ F, dif u r = v) : F.card ≤ p.L := by
  rcases lt_or_gt_of_ne hv with h₁|h₁
  · apply differences p h (-v)
    intro r hr
    have he : u r.1 - u r.2 = v := hf r hr
    exact ⟨(monotone p h).lt_iff_lt.mp (by linarith),by linarith⟩
  have hs : Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) :=
    fun a b e => (Prod.swap_swap a).symm.trans ((congrArg Prod.swap e).trans (Prod.swap_swap b))
  rw [← card_image_of_injective _ hs]
  apply differences p h v
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  have he : u r.1 - u r.2 = v := hf r hr
  exact ⟨(monotone p h).lt_iff_lt.mp (by dsimp; linarith),he⟩

end
end FibSums.Gap
