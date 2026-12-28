import AstraLive.GrowthFocus

namespace NonnegativeControl
open Set

theorem patch_count (F : Finset ℝ) {A B H W C : ℝ} (hH : 0 < H) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (h : ∀ a b, A ≤ a → a ≤ b → b ≤ B →
      (b-a ≤ 2*(H+1) ∨ ∀ x ∈ F, x < a-H ∨ b+H < x) →
      ∀ D : Finset ℝ, (∀ t ∈ D, t ∈ Icc a b ∧ f t = 0) →
        2*Real.pi*(D.card:ℝ) ≤ W*(b-a) + C) :
    ∀ a b, A ≤ a → a ≤ b → b ≤ B →
    ∀ D : Finset ℝ, (∀ t ∈ D, t ∈ Icc a b ∧ f t = 0) →
      2*Real.pi*(D.card:ℝ) ≤ W*(b-a) + (2*(F.card:ℝ)+1)*C := by
  classical
  induction F using Finset.strongInductionOn generalizing A B with
  | _ F ih =>
    intro a b ha hab hb D hd
    by_cases hall : ∀ x ∈ F, x < a-H ∨ b+H < x
    · have hh := h a b ha hab hb (.inr hall) D hd
      nlinarith [show 0 ≤ (F.card:ℝ) by positivity]
    push Not at hall
    obtain ⟨x,hx,hx₁,hx₂⟩ := hall
    let G := F.filter (fun z => a-H ≤ z ∧ z ≤ b+H)
    have hne : G.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hx₁,hx₂⟩⟩
    let s := G.max' hne
    have hs : s ∈ G := G.max'_mem hne
    obtain ⟨hs',hs₁,hs₂⟩ := Finset.mem_filter.mp hs
    let v := max a (s-H-1)
    let w := min b (s+H+1)
    have hav : a ≤ v := le_max_left _ _
    have hwb : w ≤ b := min_le_left _ _
    have hvw : v ≤ w :=
      max_le (le_min hab (by linarith)) (le_min (by linarith) (by linarith))
    have hvb := hvw.trans hwb
    have h₁ : w-v ≤ 2*(H+1) := by
      have hvl : s-H-1 ≤ v := le_max_right _ _
      have hwu : w ≤ s+H+1 := min_le_right _ _
      linarith
    have h₂ : b-w ≤ 2*(H+1) ∨ ∀ y ∈ F, y < w-H ∨ b+H < y := by
      by_cases he : b ≤ s+H+1
      · left
        rw [show w = b by exact min_eq_left he]
        linarith
      right
      have hw : w = s+H+1 := min_eq_right (le_of_not_ge he)
      intro y hy
      by_cases hy' : y ≤ b+H
      · left
        by_cases hy'' : a-H ≤ y
        · have hle : y ≤ s := G.le_max' _ (Finset.mem_filter.mpr ⟨hy,hy'',hy'⟩)
          linarith
        · linarith
      · exact Or.inr (lt_of_not_ge hy')
    let D₁ := D.filter (fun t => t ≤ v)
    let D₂ := D.filter (fun t => v ≤ t ∧ t ≤ w)
    let D₃ := D.filter (fun t => w ≤ t)
    have hc : D.card ≤ D₁.card + D₂.card + D₃.card := by
      apply le_trans (b := (D₁ ∪ D₂ ∪ D₃).card)
      · apply Finset.card_le_card
        intro t ht
        simp only [D₁,D₂,D₃,Finset.mem_union,Finset.mem_filter,ht,true_and]
        grind
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hr := h w b (ha.trans (hav.trans hvw)) hwb hb h₂ D₃ fun t ht => by
      obtain ⟨hd',hw'⟩ := Finset.mem_filter.mp ht
      exact ⟨⟨hw',(hd t hd').1.2⟩,(hd t hd').2⟩
    have hm := h v w (ha.trans hav) hvw (hwb.trans hb) (.inl h₁) D₂ fun t ht => by
      obtain ⟨hd',hl⟩ := Finset.mem_filter.mp ht
      exact ⟨hl,(hd t hd').2⟩
    have hl := ih (F.erase s) (Finset.erase_ssubset hs') (A := a) (B := v) (by
      intro u r hu hur hr hg
      apply h u r (ha.trans hu) hur (hr.trans (hvb.trans hb))
      by_cases hv : a ≤ s-H-1
      · have hv' : v = s-H-1 := max_eq_right hv
        refine hg.imp_right fun h' z hz => ?_
        by_cases hz' : z = s
        · right; linarith
        · exact h' z (Finset.mem_erase.mpr ⟨hz',hz⟩)
      · have hv' : v = a := max_eq_left (le_of_not_ge hv)
        left; linarith) a v le_rfl hav le_rfl D₁ (by
        intro t ht
        obtain ⟨ht',htv⟩ := Finset.mem_filter.mp ht
        exact ⟨⟨(hd t ht').1.1,htv⟩,(hd t ht').2⟩)
    have hcard : (F.card:ℝ) = ((F.erase s).card:ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hs').symm
    have hcc : (D.card:ℝ) ≤ (D₁.card:ℝ) + D₂.card + D₃.card := by exact_mod_cast hc
    rw [hcard]
    linarith [mul_le_mul_of_nonneg_left hcc (by positivity : 0 ≤ 2*Real.pi)]

end NonnegativeControl
