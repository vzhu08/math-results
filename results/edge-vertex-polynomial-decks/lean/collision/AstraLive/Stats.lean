import AstraLive.GraphBase
import AstraLive.Score
import AstraLive.Leaf

noncomputable section
namespace GraphPolynomial.Peel

variable {n : ℕ}

private lemma deck_witness {A B : Mat n} {g : Mat n → Pair n → Mat n}
    (h : deck A g = deck B g) {e : Pair n} (he : e ∈ edges A) :
    ∃ f ∈ edges B, (g B f).charpoly = (g A e).charpoly := by
  have hm : (g A e).charpoly ∈ deck A g :=
    Multiset.mem_map_of_mem (fun i => (g A i).charpoly) he
  rw [h] at hm
  exact Multiset.mem_map.mp hm

theorem transfer {A B : Mat n} (hd : agree A B) {e : Pair n} (he : e ∈ edges A) :
    ∃ f ∈ edges B, val (del A e) Finset.univ = val (del B f) Finset.univ := by
  obtain ⟨f, hf, h⟩ := deck_witness hd.1 he
  refine ⟨f, hf, ?_⟩
  rw [← val_univ, ← val_univ, h]

/-- Each pinned polynomial contributes a uniquely determined score, even
when the polynomial occurs with multiplicity in the deck. -/
private lemma sum_pin {A B : Mat n} (ha : Simple A) (hb : Simple B) (hd : agree A B)
    (F : Polynomial ℤ → ℕ → ℕ) :
    (∑ e ∈ edges A, F (pin A e).charpoly (score A e)) =
      ∑ e ∈ edges B, F (pin B e).charpoly (score B e) := by
  classical
  let s (p : Polynomial ℤ) : ℕ :=
    if h : ∃ e ∈ edges A, (pin A e).charpoly = p then score A h.choose else 0
  have hs (D : Mat n) (hD : Simple D) (h : deck A pin = deck D pin) (e : Pair n)
      (he : e ∈ edges D) : s (pin D e).charpoly = score D e := by
    have hm : (edges A).card = (edges D).card := by
      simpa only [deck, Multiset.card_map, Finset.card_val] using congrArg Multiset.card h
    have hw := deck_witness h.symm he
    dsimp only [s]
    rw [dite_eq_left hw]
    exact score_of_pin ha hD hm hw.choose_spec.1 he hw.choose_spec.2
  have lift_sum (D : Mat n) (hD : Simple D) (h : deck A pin = deck D pin) :
      (∑ e ∈ edges D, F (pin D e).charpoly (score D e)) =
        ((deck D pin).map (fun p => F p (s p))).sum := by
    rw [deck, Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro e he
    simp only [Function.comp_apply, hs D hD h e he]
  rw [lift_sum A ha rfl, lift_sum B hb hd.2, hd.2]

def marked (A : Mat n) :=
  (edges A).filter fun e => Odd ((pin A e).charpoly.coeff 2)

theorem stats {A B : Mat n} (ha : Simple A) (hb : Simple B) (hd : agree A B) :
    (marked A).card = (marked B).card ∧
    (∑ e ∈ marked A, score A e) = (∑ e ∈ marked B, score B e) ∧
    (∑ e ∈ edges A, score A e) = (∑ e ∈ edges B, score B e) := by
  refine ⟨?_, ?_, sum_pin ha hb hd (fun _ s => s)⟩
  · simpa only [marked, Finset.sum_boole, Nat.cast_id] using
      sum_pin ha hb hd (fun p _ => if Odd (p.coeff 2) then 1 else 0)
  · rw [marked, marked, Finset.sum_filter, Finset.sum_filter]
    exact sum_pin ha hb hd (fun p s => if Odd (p.coeff 2) then s else 0)

end GraphPolynomial.Peel
