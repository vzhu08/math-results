import AstraLive.Exclusive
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

theorem win_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (P : Set G) (C : G → Set G)
    (side : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P))
    (same : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → C a = C b)
    (nonempty : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → C a ≠ ∅) (H : Set G → G → Fin n → Bool)  (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c) :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    (∀ g a b, C a ≠ ∅ → C a = C b → (a ∈ P ↔ b ∉ P) →
      (∃ i ∈ U g a, (H (C a) g i = true ↔ a ∈ P)) ∨
      (∃ i ∈ U (g+a) (-a), (H (C (-a)) (g+a) i = true ↔ -a ∈ P))) →
    ∀ u a, a ≠ 0 → (∃ b, b ≠ 0 ∧ L (a-b) = L a + L b) →
      ∃ i, |x (u+a) i - x u i| = dist (x (u+a)) (x u) ∧
      (i ∈ U u a → (H (C a) u i = true ↔ a ∈ P)) ∧
      (i ∈ U (u+a) (-a) → (H (C (-a)) (u+a) i = true ↔ -a ∈ P)) := by
  intro U sel u a ha h
  obtain ⟨b, hb, hab⟩ := h
  have hcoord (p q : G) (i : Fin n) (hi : i ∈ U p q) :
      |x (p+q) i - x p i| = L q := by
    rcases hi with ⟨_, c, _, s, hs, he, _⟩
    have hnon : 0 ≤ L q := by
      simpa only [metric, sub_zero] using
        (dist_nonneg : 0 ≤ dist (x q) (x 0))
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul] at he
      rw [he, abs_of_nonneg hnon]
    · have he' : x p i - x (p+q) i = L q := by
        linarith only [he]
      rw [abs_sub_comm, he', abs_of_nonneg hnon]
  have hd : dist (x (u+a)) (x u) = L a := by
    rw [metric, add_comm u a, add_sub_cancel_right]
  rcases sel u a b (nonempty a b ha hb hab) (same a b ha hb hab)
      (side a b ha hb hab) with ⟨i, hi, hw⟩ | ⟨i, hi, hw⟩
  · refine ⟨i, (hcoord u a i hi).trans hd.symm, fun _ => hw, ?_⟩
    intro hj
    exact False.elim (exclusive_full x hx ht L metric sym short u a i hi hj)
  · have he := hcoord (u+a) (-a) i hi
    rw [add_assoc u a (-a), add_neg_cancel, add_zero, sym a, abs_sub_comm] at he
    refine ⟨i, he.trans hd.symm, ?_, fun _ => hw⟩
    intro hj
    exact False.elim (exclusive_full x hx ht L metric sym short u a i hj hi)

end SupPeriods
