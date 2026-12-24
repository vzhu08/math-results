import AstraLive.Crossmeet
import AstraLive.Exclusive
import AstraLive.Selectside
import AstraLive.Both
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

theorem decisions_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c) (P : Set G) (C : G → Set G) (neg : ∀ a, a ∈ P ↔ -a ∈ P) (cn : ∀ a, C (-a) = C a)
    (edge : ∀ a b, C a = C b → C a ≠ ∅ → a ∈ P → b ∉ P → a ≠ 0 ∧ b ≠ 0 ∧ L (a-b) = L a + L b)  :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    ∃ H : Set G → G → Fin n → Bool, ∀ g a b, C a ≠ ∅ → C a = C b → (a ∈ P ↔ b ∉ P) →
      (∃ i ∈ U g a, (H (C a) g i = true ↔ a ∈ P)) ∨
      (∃ i ∈ U (g+a) (-a), (H (C (-a)) (g+a) i = true ↔ -a ∈ P)) := by
  intro U
  refine selectside_full P C U neg cn ?_
  intro D hD hA hB
  let A : Set G := {a | C a = D ∧ a ∈ P}
  let B : Set G := {a | C a = D ∧ a ∉ P}
  have na : ∀ a, a ∈ A ↔ -a ∈ A := by
    intro a
    change (C a = D ∧ a ∈ P) ↔ (C (-a) = D ∧ -a ∈ P)
    rw [cn a, ← neg a]
  have nb : ∀ a, a ∈ B ↔ -a ∈ B := by
    intro a
    change (C a = D ∧ a ∉ P) ↔ (C (-a) = D ∧ -a ∉ P)
    rw [cn a, ← neg a]
  have cross : ∀ g a b, a ∈ A → b ∈ B →
      (∃ i, i ∈ U g a ∧ i ∈ U g b) ∧
      (∃ i, i ∈ U (g+a) (-a) ∧ i ∈ U (g+b) (-b)) := by
    rintro g a b ⟨ha, hpa⟩ ⟨hb, hpb⟩
    exact crossmeet_full x hx ht L metric sym P C neg cn edge g a b
      (ha.trans hb.symm) (fun h => hD (ha.symm.trans h)) hpa hpb
  obtain ⟨H, hl, hr⟩ := both_full A B U hA hB na nb
    (exclusive_full x hx ht L metric sym short)
    (fun g a b ha hb => (cross g a b ha hb).2)
    (fun g a b ha hb => (cross g a b ha hb).1)
  refine ⟨H, ?_⟩
  intro g a ha
  by_cases hp : a ∈ P
  · have hn : -a ∈ P := (neg a).mp hp
    rcases hl g a ⟨ha, hp⟩ with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · exact Or.inl ⟨i, hi, by simp [he, hp]⟩
    · exact Or.inr ⟨i, hi, by simp [he, hn]⟩
  · have hn : -a ∉ P := fun h => hp ((neg a).mpr h)
    rcases hr g a ⟨ha, hp⟩ with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · exact Or.inl ⟨i, hi, by simp [he, hp]⟩
    · exact Or.inr ⟨i, hi, by simp [he, hn]⟩

end SupPeriods
