module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

@[expose] public section

namespace Star
variable {V : Type} [DecidableEq V]

/-- In an adjacency matrix A with C₄ excluded, D records distinct pairs
with zero common neighbors. The count identity says AD=DA. -/
theorem local_bound (A D : V → Finset V)
    (sym : ∀ {x y}, x ∈ A y → y ∈ A x)
    (dsym : ∀ {x y}, x ∈ D y → y ∈ D x)
    (unique : ∀ {a b x y}, a ∈ A x → a ∈ A y → b ∈ A x → b ∈ A y → x ≠ y → a = b)
    (comm : ∀ x y, (A x ∩ D y).card = (D x ∩ A y).card)
    {x y : V} (adj : y ∈ A x) (triangle : y ∉ D x) :
    (D x ∩ A x).card + (D y ∩ A y).card ≤ (D x).card := by
  have exists_u (z : V) (hz : z ∈ D y ∩ A y) :
      ∃ u : V, u ∈ D x \ (D x ∩ A x) ∧ u ∈ A z := by
    obtain ⟨zd, za⟩ := Finset.mem_inter.mp hz
    have pos : 0 < (A x ∩ D z).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨adj, dsym zd⟩⟩
    rw [comm] at pos
    obtain ⟨u, hu⟩ := Finset.card_pos.mp pos
    obtain ⟨ud, ua⟩ := Finset.mem_inter.mp hu
    refine ⟨u, Finset.mem_sdiff.mpr ⟨ud, ?_⟩, ua⟩
    intro h
    have ne : x ≠ z := by
      intro he
      subst z
      exact triangle (dsym zd)
    exact triangle ((unique (Finset.mem_inter.mp h).2 ua adj (sym za) ne) ▸ ud)
  let : Nonempty V := ⟨x⟩
  choose! f hf using exists_u
  have bound : (D y ∩ A y).card ≤ (D x \ (D x ∩ A x)).card := by
    refine Finset.card_le_card_of_injOn f (fun z hz => (hf z hz).1) ?_
    intro z hz w hw he
    by_contra ne
    have hw' := (hf w hw).2
    rw [← he] at hw'
    have heq := unique (hf z hz).2 hw' (sym (Finset.mem_inter.mp hz).2)
      (sym (Finset.mem_inter.mp hw).2) ne
    have hmem := (Finset.mem_sdiff.mp (hf z hz).1).1
    exact triangle (heq ▸ hmem)
  have sub : D x ∩ A x ⊆ D x := Finset.inter_subset_left
  rw [Finset.card_sdiff_of_subset sub] at bound
  have := Finset.card_le_card sub
  omega
end Star
