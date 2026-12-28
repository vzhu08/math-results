import AstraLive.Models
import AstraLive.Pad
import AstraLive.Detect
import AstraLive.Paths
import AstraLive.Claw
import AstraLive.Trace
import AstraLive.Example

open Finset
noncomputable section
namespace GraphPolynomial
namespace Collision
open Peel

variable {n : ℕ} {A B : Mat n} {x y z a b c d : Fin n} {e : Pair n}

lemma tree_first (ha : Simple A) (hb : Simple B) (hc : collide A B)
    (hm : 0 < (edges A).card) (hn : (edges A).card < n) (hs : ¬ Split A)
    (ht : (edges A).card < (active A).card) : claw A ∧ triangle B := by
  obtain ⟨hh,hg⟩ := detect ha hb hc hm hn (forest ha hs ht)
  have he := card_match hc.1
  rw [he] at hh hg hm
  obtain ⟨hf,htri⟩ := full_cycle hb hm hh hg
  obtain ⟨hcl,h3⟩ := four_claw ha hs ht (all_four ha hb hc.1 hf)
  exact ⟨hcl,htri (he.symm.trans h3)⟩

lemma characterize (hp : 0 < n) (ha : Simple A) (hb : Simple B)
    (hm : 0 < (edges A).card) (hc : collide A B) :
    triangle A ∧ claw B ∨ claw A ∧ triangle B := by
  have hn : (edges A).card < n := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · exact hc.2 (equal_order hp ha hb h.symm ((card_match hc.1).symm.trans h.symm) hc.1)
    exact hc.2 (((edgeDeckCoefficients n hp).2 A B ha hb hc.1.1 hc.1.2).2 h)
  have hs : ¬ Split A := fun h => hc.2 (split_equal hp ha hb hc.1 h)
  have ht : ¬ Split B := fun h => (swap hc).2 (split_equal hp hb ha (swap hc).1 h)
  by_cases h : (edges A).card < (active A).card
  · exact .inr (tree_first ha hb hc hm hn hs h)
  have he := card_match hc.1
  have hh : (edges A).card < (active B).card := by
    by_contra! h'
    exact hc.2 (trim_equal ha hb hc.1 hm (le_of_not_gt h) h')
  rw [he] at hh hn hm
  exact .inl (tree_first hb ha (swap hc) hm hn ht hh).symm

lemma build (ha : Simple A) (hb : Simple B) (ht : triangle A) (hc : claw B) :
    collide A B := by
  refine ⟨?_, triangle_ne ha hb ht hc⟩
  obtain ⟨f,hf,h⟩ := ht
  have h₁ : f 0 ≠ f 1 := hf.ne (by decide)
  have h₂ : f 0 ≠ f 2 := hf.ne (by decide)
  have h₃ : f 1 ≠ f 2 := hf.ne (by decide)
  exact match_decks (tri_good ha ⟨f,hf,h⟩ h₁ h₂ h₃) (claw_good hb hc h₁ h₂ h₃)

end Collision
end GraphPolynomial
