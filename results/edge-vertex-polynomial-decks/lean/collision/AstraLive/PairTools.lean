import AstraLive.SparseBase

open Finset
noncomputable section
namespace GraphPolynomial
namespace Collision
open Peel

variable {n : ℕ} {A B : Mat n} {x y z a b c d : Fin n} {e : Pair n}

lemma card_match (hd : agree A B) : (edges A).card = (edges B).card := by
  simpa only [deck, Multiset.card_map, Finset.card_val] using congrArg Multiset.card hd.2

lemma swap (hc : collide A B) : collide B A :=
  ⟨⟨hc.1.1.symm,hc.1.2.symm⟩,Ne.symm hc.2⟩

lemma all_four (ha : Simple A) (hb : Simple B) (hd : agree A B) (h : four B) : four A := by
  intro e he
  have hc : (pin A e).charpoly ∈ deck B pin := by
    rw [← hd.2]
    exact Multiset.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨f,hf,hp⟩ := Multiset.mem_map.mp hc
  exact (score_of_pin ha hb (card_match hd) he hf hp.symm).trans (h f hf)

lemma pair_eq : pair a b = pair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with h|h <;> rcases le_total c d with h'|h' <;>
    simp only [pair, Prod.mk.injEq, min_def, max_def] <;> split_ifs <;> omega

lemma sorted (he : e.1 < e.2) : pair a b = e ↔ (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
  simp only [pair, Prod.ext_iff, min_def, max_def]
  split_ifs <;> omega

lemma adj_iff (ha : Simple A) : A a b = 1 ↔ pair a b ∈ edges A := by
  rw [edge_iff]
  unfold pair
  rcases lt_trichotomy a b with h|rfl|h
  · simp [min_eq_left h.le,max_eq_right h.le,h]
  · simp [ha.1]
  · simp [min_eq_right h.le,max_eq_left h.le,h,ha.2.1 b a]

end Collision
end GraphPolynomial
