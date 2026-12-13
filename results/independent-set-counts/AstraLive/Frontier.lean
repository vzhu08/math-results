import AstraLive.Cone
import Mathlib.Tactic.NormNum

/-! Sum over all eligible parents at once. Children outside this finite
set have already reached the threshold and can be counted by two totals. -/

open Finset
namespace Spine.Lower

open Classical in
noncomputable def parents (N : ℕ) : Finset (ℕ × ℕ) :=
  (range (N+1) ×ˢ range (N+1)).filter fun p => strict p ∧ represented p ∧ 3 * D p ≤ N

noncomputable def offspring (N : ℕ) := (parents N ×ˢ range 5).image child

noncomputable def boundary (N : ℕ) := offspring N \ parents N

variable {N : ℕ} {p : ℕ × ℕ}

theorem parent_iff : p ∈ parents N ↔ strict p ∧ represented p ∧ 3 * D p ≤ N := by
  classical
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_, h⟩⟩
  have hu := h.2.2
  unfold D at hu
  exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩

theorem inject_children (N : ℕ) :
    Set.InjOn child ↑(parents N ×ˢ range 5) := by
  rintro ⟨p, a⟩ hp ⟨q, b⟩ hq h
  exact recover (parent_iff.mp (mem_product.mp hp).1).1
    (parent_iff.mp (mem_product.mp hq).1).1 h

theorem child_facts (h : p ∈ offspring N) :
    strict p ∧ 3 < p.1 ∧ represented p ∧ p.1 + p.2 ≤ N := by
  obtain ⟨⟨q, a⟩, hm, rfl⟩ := mem_image.mp h
  obtain ⟨hp, ha⟩ := mem_product.mp hm
  obtain ⟨hs, hr, hu⟩ := parent_iff.mp hp
  have h4 : a ≤ 4 := Nat.le_of_lt_succ (mem_range.mp ha)
  exact ⟨(next_strict hs a).1, (next_strict hs a).2, next_rep hr h4,
    (next_size hs h4).trans hu⟩

theorem anchor (hN : 129 ≤ N) : (3, 2) ∈ parents N := by
  apply parent_iff.mpr
  refine ⟨by norm_num [strict], ⟨[1], by simp [small], ?_⟩, hN⟩
  rw [pair_cons, pair_nil]
  rfl

theorem outside (N : ℕ) : (3, 2) ∉ offspring N := by
  intro h
  exact Nat.lt_irrefl _ (child_facts h).2.1

theorem at_boundary (h : p ∈ boundary N) : N < 3 * D p := by
  obtain ⟨hi, ho⟩ := mem_sdiff.mp h
  obtain ⟨hs, _, hr, _⟩ := child_facts hi
  exact lt_of_not_ge fun hl ↦ ho (parent_iff.mpr ⟨hs, hr, hl⟩)

theorem boundary_card (N : ℕ) : (boundary N).card ≤ (restricted N).card ^ 2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.1 + p.2))
  · intro p hp
    obtain ⟨hs, _, hr, hu⟩ := child_facts (mem_sdiff.mp hp).1
    exact count_pair hr hs hu
  · rintro ⟨t, e⟩ _ ⟨u, v⟩ _ h
    simp only [Prod.mk.injEq] at *
    omega

end Spine.Lower
