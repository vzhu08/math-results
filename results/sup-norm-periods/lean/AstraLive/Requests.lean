import AstraLive.Adjacent
import AstraLive.Consistent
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

theorem requests_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (P : Set G) (C : G → Set G)
    (side : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P))
    (same : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → C a = C b)
    (nonempty : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → C a ≠ ∅) (H : Set G → G → Fin n → Bool)  :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    ∃ s : G → Fin n → Bool, ∀ u a i, a ≠ 0 → (i ∈ U u a → (H (C a) u i = true ↔ a ∈ P)) →
      (x u i - x (u+a) i = dist (x u) (x (u+a)) → s u i = true) ∧
      (x (u+a) i - x u i = dist (x u) (x (u+a)) → s u i = false) := by
  intro U
  let R : G → Fin n → G → Bool → Prop := fun u i a t =>
    a ≠ 0 ∧ (if t then x u i - x (u+a) i else x (u+a) i - x u i) = L a
  have opp : ∀ u i a b, R u i a true → R u i b false →
      i ∈ U u a ∧ i ∈ U u b ∧ C a = C b ∧ (a ∈ P ↔ b ∉ P) := by
    rintro u i a b ⟨ha, ea⟩ ⟨hb, eb⟩
    change x u i - x (u+a) i = L a at ea
    change x (u+b) i - x u i = L b at eb
    have one : (-1 : ℝ) * x (u+a) i - (-1 : ℝ) * x u i = L a := by
      linarith only [ea]
    have two : (-1 : ℝ) * x u i - (-1 : ℝ) * x (u+b) i = L b := by
      linarith only [eb]
    have hab := (adjacent_full x hx ht L metric sym u a b ha hb i (-1)
      (Or.inr rfl) one two).1
    refine ⟨⟨ha, b, hb, -1, Or.inr rfl, one, two⟩,
      ⟨hb, a, ha, 1, Or.inl rfl, ?_, ?_⟩,
      same a b ha hb hab, side a b ha hb hab⟩
    · simpa only [one_mul] using eb
    · simpa only [one_mul] using ea
  obtain ⟨s, hs⟩ := consistent_full P C R U opp H
  refine ⟨s, ?_⟩
  intro u a i ha hH
  have hd : dist (x u) (x (u+a)) = L a := by
    rw [metric, ← neg_sub (u+a) u, add_sub_cancel_left, sym]
  rw [hd]
  constructor
  · intro h
    exact hs u i a true ⟨ha, h⟩ hH
  · intro h
    exact hs u i a false ⟨ha, h⟩ hH

end SupPeriods
