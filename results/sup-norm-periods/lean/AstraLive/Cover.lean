import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SupPeriods

theorem cover_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (A B : Set G) (U : G → G → Set (Fin n)) (p : G → Fin n)
    (na : ∀ a, a ∈ A ↔ -a ∈ A) (nb : ∀ a, a ∈ B ↔ -a ∈ B)
    (pa : ∀ g a, a ∈ A → ∃ i ∈ U g a, i ≤ p g)
    (pb : ∀ g b, b ∈ B → ∃ i ∈ U g b, p g ≤ i) (c : G → Bool) :
    let left := fun g a => a ∈ A ∧ ∀ i ∈ U g a, p g ≤ i
    let right := fun g b => b ∈ B ∧ ∀ i ∈ U g b, i ≤ p g
    let E := fun (R : G → G → Prop) g h => R g (h-g) ∧ R h (g-h)
    (∀ g h, E left g h → c g = true ∨ c h = true) →
    (∀ g h, E right g h → c g = false ∨ c h = false) →
    ∃ H : G → Fin n → Bool,
      (∀ g a, a ∈ A → (∃ i ∈ U g a, H g i = true) ∨ (∃ i ∈ U (g+a) (-a), H (g+a) i = true)) ∧
      (∀ g b, b ∈ B → (∃ i ∈ U g b, H g i = false) ∨ (∃ i ∈ U (g+b) (-b), H (g+b) i = false)) := by
  intro left right E hl hr
  let H : G → Fin n → Bool := fun g i =>
    if i < p g then true else if p g < i then false else c g
  have hp (g : G) : H g (p g) = c g := by
    simp [H]
  have d₁ (g a : G) : g + a - g = a := by
    exact sub_eq_iff_eq_add.mpr (add_comm g a)
  have d₂ (g a : G) : g - (g + a) = -a := by
    rw [← neg_sub, d₁]
  refine ⟨H, ?_, ?_⟩
  · intro g a ha
    by_cases h₁ : ∃ i ∈ U g a, i < p g
    · obtain ⟨i, hi, hlt⟩ := h₁
      exact Or.inl ⟨i, hi, by simp [H, hlt]⟩
    by_cases h₂ : ∃ i ∈ U (g + a) (-a), i < p (g + a)
    · obtain ⟨i, hi, hlt⟩ := h₂
      exact Or.inr ⟨i, hi, by simp [H, hlt]⟩
    have ha' : -a ∈ A := (na a).mp ha
    have l₁ : ∀ i ∈ U g a, p g ≤ i := by
      intro i hi
      exact le_of_not_gt (fun h => h₁ ⟨i, hi, h⟩)
    have l₂ : ∀ i ∈ U (g + a) (-a), p (g + a) ≤ i := by
      intro i hi
      exact le_of_not_gt (fun h => h₂ ⟨i, hi, h⟩)
    have he : E left g (g + a) := by
      unfold E
      rw [d₁, d₂]
      exact ⟨⟨ha, l₁⟩, ⟨ha', l₂⟩⟩
    rcases hl g (g + a) he with hg | hg
    · obtain ⟨i, hi, hle⟩ := pa g a ha
      refine Or.inl ⟨i, hi, ?_⟩
      rw [le_antisymm hle (l₁ i hi), hp, hg]
    · obtain ⟨i, hi, hle⟩ := pa (g + a) (-a) ha'
      refine Or.inr ⟨i, hi, ?_⟩
      rw [le_antisymm hle (l₂ i hi), hp, hg]
  · intro g b hb
    by_cases h₁ : ∃ i ∈ U g b, p g < i
    · obtain ⟨i, hi, hlt⟩ := h₁
      exact Or.inl ⟨i, hi, by simp [H, hlt, not_lt_of_ge hlt.le]⟩
    by_cases h₂ : ∃ i ∈ U (g + b) (-b), p (g + b) < i
    · obtain ⟨i, hi, hlt⟩ := h₂
      exact Or.inr ⟨i, hi, by simp [H, hlt, not_lt_of_ge hlt.le]⟩
    have hb' : -b ∈ B := (nb b).mp hb
    have r₁ : ∀ i ∈ U g b, i ≤ p g := by
      intro i hi
      exact le_of_not_gt (fun h => h₁ ⟨i, hi, h⟩)
    have r₂ : ∀ i ∈ U (g + b) (-b), i ≤ p (g + b) := by
      intro i hi
      exact le_of_not_gt (fun h => h₂ ⟨i, hi, h⟩)
    have he : E right g (g + b) := by
      unfold E
      rw [d₁, d₂]
      exact ⟨⟨hb, r₁⟩, ⟨hb', r₂⟩⟩
    rcases hr g (g + b) he with hg | hg
    · obtain ⟨i, hi, hle⟩ := pb g b hb
      refine Or.inl ⟨i, hi, ?_⟩
      rw [le_antisymm (r₁ i hi) hle, hp, hg]
    · obtain ⟨i, hi, hle⟩ := pb (g + b) (-b) hb'
      refine Or.inr ⟨i, hi, ?_⟩
      rw [le_antisymm (r₂ i hi) hle, hp, hg]

end SupPeriods
