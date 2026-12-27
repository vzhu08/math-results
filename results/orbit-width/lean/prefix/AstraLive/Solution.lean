import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

theorem OrbitWidth.prefix
    {X Ω Y : Type*} [AddCommGroup X] [Fintype Ω]
    (U : Finset X) (S : Ω → X) (z : Ω → Y) (bad : Y → Finset X)
    (invariant : ∀ u ∈ U, ∃ e : Ω ≃ Ω, ∀ w,
      S (e w) = S w + u ∧ z (e w) = z w)
    (M : ℕ) (bound : ∀ y, (bad y).card ≤ M) (x : X) :
    U.card * (Finset.univ.filter (fun w => x + S w ∈ bad (z w))).card ≤
      Fintype.card Ω * M := by
  classical
  let event (w : Ω) : ℕ := if x + S w ∈ bad (z w) then 1 else 0
  let shifted (u : X) (w : Ω) : ℕ := if x + S w + u ∈ bad (z w) then 1 else 0
  have he (u : X) (hu : u ∈ U) : ∑ w, event w = ∑ w, shifted u w := by
    obtain ⟨e,h⟩ := invariant u hu
    rw [← e.sum_comp event]
    apply Finset.sum_congr rfl
    intro w _
    simp only [event,shifted,(h w).1,(h w).2,add_assoc]
  have hw (w : Ω) : ∑ u ∈ U, shifted u w ≤ M := by
    let p := fun u => x + S w + u ∈ bad (z w)
    have h : (U.filter p).card ≤ (bad (z w)).card := by
      apply Finset.card_le_card_of_injOn (fun u => x + S w + u)
      · intro u hu
        exact (Finset.mem_filter.mp hu).2
      · intro u _ v _ heq
        exact add_left_cancel heq
    rw [Finset.card_filter] at h
    exact h.trans (bound _)
  rw [Finset.card_filter]
  calc
    U.card * ∑ w, event w = ∑ _u ∈ U, ∑ w, event w := by simp
    _ = ∑ u ∈ U, ∑ w, shifted u w := Finset.sum_congr rfl he
    _ = ∑ w, ∑ u ∈ U, shifted u w := Finset.sum_comm
    _ ≤ ∑ _w : Ω, M := Finset.sum_le_sum (fun w _ => hw w)
    _ = Fintype.card Ω * M := by simp
