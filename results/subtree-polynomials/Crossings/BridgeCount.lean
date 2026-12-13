module

public import Crossings.Bridge

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph Finset
variable {V W : Type}

def atRoot (G : SimpleGraph V) (v : V) (x : ℝ) (s : Finset V) : ℝ := by
  classical
  exact if v ∈ s then term G x s else 0

def rooted [Fintype V] (G : SimpleGraph V) (v : V) (x : ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset V).powerset, atRoot G v x s

@[simp] theorem term_empty (G : SimpleGraph V) (x : ℝ) : term G x ∅ = 0 := by
  have hn : ¬(G.induce (↑(∅ : Finset V) : Set V)).Connected := by
    intro h
    obtain ⟨⟨u, hu⟩⟩ := h.nonempty
    simp at hu
  simp [term, hn]

@[simp] theorem atRoot_empty (G : SimpleGraph V) (v : V) (x : ℝ) :
    atRoot G v x ∅ = 0 := by simp [atRoot]

theorem bridge_left (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (x : ℝ) (s : Finset V) :
    term (bridge G H v w) x (s.disjSum ∅) = term G x s := by
  rw [disjSum_empty]
  apply term_map
  intro a b
  simp [bridge, edge_adj]

theorem bridge_right (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (x : ℝ) (t : Finset W) :
    term (bridge G H v w) x ((∅ : Finset V).disjSum t) = term H x t := by
  rw [empty_disjSum]
  apply term_map
  intro a b
  simp [bridge, edge_adj]

variable [Fintype V] [Fintype W]

/-- Split a sum over the subsets of a disjoint union. -/
theorem split_sum (f : Finset (V ⊕ W) → ℝ) :
    ∑ s ∈ (univ : Finset (V ⊕ W)).powerset, f s =
      ∑ s ∈ (univ : Finset V).powerset, ∑ t ∈ (univ : Finset W).powerset, f (s.disjSum t) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun z _ => z.1.disjSum z.2)
  · intro z _
    simp
  · intro a _ b _ h
    exact Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2
  · intro s _
    exact ⟨(s.toLeft, s.toRight), by simp, toLeft_disjSum_toRight⟩
  · exact fun _ _ => rfl

open scoped Classical in
theorem collapse (f h : Finset V → ℝ) (g k : Finset W → ℝ) :
    (∑ s ∈ (univ : Finset V).powerset, ∑ t ∈ (univ : Finset W).powerset,
      ((if t = ∅ then f s else 0) + (if s = ∅ then g t else 0) + h s * k t)) =
    (∑ s ∈ (univ : Finset V).powerset, f s) + (∑ t ∈ (univ : Finset W).powerset, g t) +
    (∑ s ∈ (univ : Finset V).powerset, h s) * (∑ t ∈ (univ : Finset W).powerset, k t) := by
  classical
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  congr 2
  · simp
  · rw [sum_comm]
    simp

end Crossings
