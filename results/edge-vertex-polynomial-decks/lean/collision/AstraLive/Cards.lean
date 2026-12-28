import AstraLive.PairTools
import AstraLive.Fork

open Finset
noncomputable section
namespace GraphPolynomial
namespace Collision
open Peel

variable {n : ℕ} {A B : Mat n} {x y z a b c d : Fin n} {e : Pair n}

lemma card_shape (ha : Simple A) (he : edges A = {e,pair x y,pair x z})
    (hne : pair x y ≠ e) (hne' : pair x z ≠ e)
    (hh : x ∈ ends e ∨ (y ∈ ends e ∧ z ∈ ends e)) :
    del A e = fork x y z ∧ pin A e = 0 := by
  have hel := (edge_iff.mp (show e ∈ edges A by rw [he]; simp)).1
  have h (i j : Fin n) : A i j = 1 ↔
      pair i j = e ∨ pair i j = pair x y ∨ pair i j = pair x z := by
    rw [adj_iff ha,he]
    simp
  constructor
  · ext i j
    by_cases hdel : pair i j = e
    · have hn : pair i j ≠ pair x y := by rw [hdel]; exact Ne.symm hne
      have hn' : pair i j ≠ pair x z := by rw [hdel]; exact Ne.symm hne'
      rw [Ne,pair_eq] at hn hn'
      rw [sorted hel] at hdel
      simp only [del, fork, Matrix.of_apply, ite_eq_left hdel]
      split <;> grind
    · have hs := (not_congr (sorted (a := i) (b := j) hel)).mp hdel
      have heq := h i j
      rw [pair_eq,pair_eq] at heq
      simp only [del, fork, Matrix.of_apply, ite_eq_right hs]
      have := ha.2.2 i j
      split <;> grind
  · ext i j
    simp only [pin, Matrix.of_apply, Matrix.zero_apply]
    split
    · rfl
    have heq := h i j
    rw [sorted hel,pair_eq,pair_eq] at heq
    simp only [in_ends] at hh
    have := ha.2.2 i j
    grind

lemma ends_pair (a b : Fin n) : ends (pair a b) = {a,b} := by
  rcases le_total a b with h|h
  · simp [pair,ends,min_eq_left h,max_eq_right h]
  · simp [pair,ends,min_eq_right h,max_eq_left h,pair_comm]

lemma symm_pair (a b : Fin n) : pair a b = pair b a :=
  pair_eq.mpr (.inr ⟨rfl,rfl⟩)

def Good (A : Mat n) (p : Polynomial ℤ) : Prop :=
  (edges A).card = 3 ∧ ∀ e ∈ edges A, (del A e).charpoly = p ∧ pin A e = 0

lemma good_card (ha : Simple A) (he : edges A = {e,pair x y,pair x z})
    (hne : pair x y ≠ e) (hne' : pair x z ≠ e)
    (hh : x ∈ ends e ∨ (y ∈ ends e ∧ z ∈ ends e))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (del A e).charpoly = (fork a b c).charpoly ∧ pin A e = 0 := by
  obtain ⟨hd,hp⟩ := card_shape ha he hne hne' hh
  rw [hd]
  exact ⟨fork_poly hxy hxz hyz hab hac hbc, hp⟩

end Collision
end GraphPolynomial
