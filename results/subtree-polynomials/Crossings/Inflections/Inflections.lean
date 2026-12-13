module

public import Crossings.Inflections.Basic

@[expose] public section

/-! An inflection means an actual local reversal of the sign of the second
derivative. Merely testing for three distinct zeros would not suffice. -/

noncomputable section
namespace NodeReliability
open Set

/-- Strictly negative immediately to the left, strictly positive on the right. -/
def UpCross (g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ a b : ℝ, a < t ∧ t < b ∧
    (∀ x ∈ Ioo a t, g x < 0) ∧ (∀ x ∈ Ioo t b, 0 < g x)

/-- An interior inflection of a reliability polynomial on the probability interval. -/
def Inflection (f : ℝ → ℝ) (t : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv f) t = 0 ∧
    (UpCross (deriv (deriv f)) t ∨ UpCross (-(deriv (deriv f))) t)

/-- Three ordered inflections and no other interior inflections. -/
def ExactlyThree (f : ℝ → ℝ) : Prop :=
  ∃ x y z : ℝ, x < y ∧ y < z ∧ ∀ t, Inflection f t ↔ t = x ∨ t = y ∨ t = z

private theorem up {g : ℝ → ℝ} (cg : Continuous g) {a b x : ℝ}
    (ha : g a < 0) (hb : 0 < g b) (hx : x ∈ Ioo a b)
    (onlyRoot : ∀ t ∈ Ioo a b, g t = 0 → t = x) : UpCross g x := by
  refine ⟨a, b, hx.1, hx.2, ?_, ?_⟩
  · intro s hs
    rcases lt_trichotomy (g s) 0 with h | h | h
    · exact h
    · exact (hs.2.ne (onlyRoot s ⟨hs.1, hs.2.trans hx.2⟩ h)).elim
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo hs.1.le cg.continuousOn
      (show 0 ∈ Ioo (g a) (g s) from ⟨ha, h⟩)
    exact ((ht.2.trans hs.2).ne (onlyRoot t ⟨ht.1, ht.2.trans (hs.2.trans hx.2)⟩ ht')).elim
  · intro s hs
    rcases lt_trichotomy 0 (g s) with h | h | h
    · exact h
    · exact (hs.1.ne' (onlyRoot s ⟨hx.1.trans hs.1, hs.2⟩ h.symm)).elim
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo hs.2.le cg.continuousOn
      (show 0 ∈ Ioo (g s) (g b) from ⟨h, hb⟩)
    exact ((hs.1.trans ht.1).ne' (onlyRoot t ⟨hx.1.trans (hs.1.trans ht.1), ht.2⟩ ht')).elim

theorem one_of_signs {f g : ℝ → ℝ} (eq : deriv (deriv f) = g) (cg : Continuous g)
    (left : g 0 < 0) (right : 0 < g 1)
    (bound : ∀ x y : ℝ, 0 < x → x < y → y < 1 → g x = 0 → g y = 0 → False) :
    ∃! x, Inflection f x := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) cg.continuousOn
    (show 0 ∈ Ioo (g 0) (g 1) from ⟨left, right⟩)
  have onlyRoot : ∀ t ∈ Ioo (0:ℝ) 1, g t = 0 → t = x := by
    intro t ht hz
    rcases lt_trichotomy t x with h | h | h
    · exact (bound t x ht.1 h hx.2 hz he).elim
    · exact h
    · exact (bound x t hx.1 h ht.2 he hz).elim
  unfold Inflection
  rw [eq]
  exact ⟨x, ⟨hx, he, Or.inl (up cg left right hx onlyRoot)⟩, fun y h => onlyRoot y h.1 h.2.1⟩

theorem three_of_signs {f g : ℝ → ℝ} (eq : deriv (deriv f) = g) (cg : Continuous g)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1)
    (s₀ : g 0 < 0) (s₁ : 0 < g a) (s₂ : g b < 0) (s₃ : 0 < g c)
    (bound : ∀ x y z w : ℝ, 0 < x → x < y → y < z → z < w → w < 1 →
      g x = 0 → g y = 0 → g z = 0 → g w = 0 → False) : ExactlyThree f := by
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo ha.le cg.continuousOn
    (show 0 ∈ Ioo (g 0) (g a) from ⟨s₀, s₁⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' hab.le cg.continuousOn
    (show 0 ∈ Ioo (g b) (g a) from ⟨s₂, s₁⟩)
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo hbc.le cg.continuousOn
    (show 0 ∈ Ioo (g b) (g c) from ⟨s₂, s₃⟩)
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  have hz1 := hz.2.trans hc
  have allRoots : ∀ t ∈ Ioo (0:ℝ) 1, g t = 0 → t = x ∨ t = y ∨ t = z := by
    intro t ht et
    rcases lt_trichotomy t x with h | h | h
    · exact (bound t x y z ht.1 h hxy hyz hz1 et ex ey ez).elim
    · exact .inl h
    rcases lt_trichotomy t y with k | k | k
    · exact (bound x t y z hx.1 h k hyz hz1 ex et ey ez).elim
    · exact .inr (.inl k)
    rcases lt_trichotomy t z with l | l | l
    · exact (bound x y t z hx.1 hxy k l hz1 ex ey et ez).elim
    · exact .inr (.inr l)
    · exact (bound x y z t hx.1 hxy hyz l ht.2 ex ey ez et).elim
  refine ⟨x, y, z, hxy, hyz, fun t => ?_⟩
  unfold Inflection
  rw [eq]
  refine ⟨fun h => allRoots t h.1 h.2.1, ?_⟩
  rintro (rfl | rfl | rfl)
  · refine ⟨⟨hx.1, hxy.trans (hyz.trans hz1)⟩, ex, .inl (up cg s₀ s₁ hx ?_)⟩
    intro u hu eu
    rcases allRoots u ⟨hu.1, hu.2.trans (hab.trans (hbc.trans hc))⟩ eu with e | rfl | rfl
    · exact e
    · exact (hu.2.asymm hy.1).elim
    · exact (hu.2.asymm (hab.trans hz.1)).elim
  · refine ⟨⟨ha.trans hy.1, hyz.trans hz1⟩, ey, .inr (up cg.neg
      (neg_neg_of_pos s₁) (neg_pos.mpr s₂) hy ?_)⟩
    intro u hu eu
    rcases allRoots u ⟨ha.trans hu.1, hu.2.trans (hbc.trans hc)⟩ (neg_eq_zero.mp eu) with rfl | e | rfl
    · exact (hu.1.asymm hx.2).elim
    · exact e
    · exact (hu.2.asymm hz.1).elim
  · refine ⟨⟨(ha.trans hab).trans hz.1, hz1⟩, ez, .inl (up cg s₂ s₃ hz ?_)⟩
    intro u hu eu
    rcases allRoots u ⟨(ha.trans hab).trans hu.1, hu.2.trans hc⟩ eu with rfl | rfl | e
    · exact (hu.1.asymm (hx.2.trans hab)).elim
    · exact (hu.1.asymm hy.2).elim
    · exact e

end NodeReliability
