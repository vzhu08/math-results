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

theorem pivot_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (A B : Set G) (ha : A.Nonempty) (hb : B.Nonempty)
    (U : G → Set (Fin n)) (meet : ∀ a ∈ A, ∀ b ∈ B, ∃ i, i ∈ U a ∧ i ∈ U b) :
    ∃ p : Fin n, (∃ a ∈ A, p ∈ U a) ∧
      (∀ a ∈ A, ∃ i ∈ U a, i ≤ p) ∧ (∀ b ∈ B, ∃ i ∈ U b, p ≤ i) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hb
  have hmin : ∀ a : A, ∃ p : Fin n, p ∈ U a ∧ ∀ i ∈ U a, p ≤ i := by
    intro a
    obtain ⟨i, hi, _⟩ := meet a a.property b₀ hb₀
    have hne : (U a).toFinset.Nonempty :=
      ⟨i, Set.mem_toFinset.mpr hi⟩
    refine ⟨(U a).toFinset.min' hne, ?_, ?_⟩
    · exact Set.mem_toFinset.mp (Finset.min'_mem _ hne)
    · intro j hj
      exact Finset.min'_le _ j (Set.mem_toFinset.mpr hj)
  let f : A → Fin n := fun a => Classical.choose (hmin a)
  have hf : ∀ a : A, f a ∈ U a ∧ ∀ i ∈ U a, f a ≤ i :=
    fun a => Classical.choose_spec (hmin a)
  obtain ⟨a₀, ha₀⟩ := ha
  have hne : (Finset.univ : Finset A).Nonempty :=
    ⟨⟨a₀, ha₀⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨f a, ⟨a, a.property, (hf a).1⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨f ⟨x, hx⟩, (hf ⟨x, hx⟩).1, hmax ⟨x, hx⟩ (Finset.mem_univ _)⟩
  · intro b hb'
    obtain ⟨i, hia, hib⟩ := meet a a.property b hb'
    exact ⟨i, hib, (hf a).2 i hia⟩

end SupPeriods
