import AstraLive.Distinct
import AstraLive.Count
import Mathlib.Data.Fintype.BigOperators

namespace Nussbaum

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

open scoped Classical in
noncomputable def points (D : Set G) : Finset G :=
  Finset.univ.filter (· ∈ D)

omit [AddCommGroup G] in
theorem in_points {D : Set G} {x : G} : x ∈ points D ↔ x ∈ D := by
  classical
  simp [points]

theorem fewer {D : Set G} {H : AddSubgroup G}
    (ht : Period D < H) (he : Period (Full D H) = H) :
    (points (Full D H)).card < (points D).card := by
  classical
  apply Finset.card_lt_card
  constructor
  · intro x hx
    exact in_points.mpr (by simpa using (in_points.mp hx) 0 H.zero_mem)
  intro h
  have eq : D = Full D H := by
    apply Set.Subset.antisymm
    · exact fun _ hx => in_points.mp (h (in_points.mpr hx))
    · exact fun _ hx => by simpa using hx 0 H.zero_mem
  rw [← eq] at he
  exact ht.ne he

/-- Any vertex set containing all faces in this family has at least
as many elements as there are indices. -/
theorem packing {F : G → Face n} {D : Set G} {V : Finset (Vertex n)}
    (hg : Graph F D) (inj : Function.Injective F)
    (hv : ∀ g x, Fits (F g) x → x ∈ V) :
    Fintype.card G ≤ V.card := by
  classical
  generalize hk : (points D).card = k
  induction k using Nat.strong_induction_on generalizing F D with
  | ind k ih =>
    by_cases hex : ∃ L : AddSubgroup G, Period D < L ∧ (L : Set G) ⊆ D
    · obtain ⟨H, ht, hD, he, hr⟩ := select_group D hex
      have hlt := fewer ht he
      rw [hk] at hlt
      exact ih _ hlt (graph_shrink hg hD ht.le) (shrink_inj hg hD ht.le he hr inj)
        (fun g x hf => hv g x (unshrink hf)) rfl
    · exact terminal_count hg inj hv hex

theorem cube_bound {F : G → Face n} {D : Set G} (hg : Graph F D)
    (inj : Function.Injective F) : Fintype.card G ≤ 2 ^ n := by
  have h := packing (V := Finset.univ) hg inj (fun _ _ _ => Finset.mem_univ _)
  simpa [Vertex, Fintype.card_fun] using h

end Nussbaum
