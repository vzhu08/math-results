module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Crossings
open SimpleGraph Finset
variable {V W : Type}

def term (G : SimpleGraph V) (x : ℝ) (s : Finset V) : ℝ := by
  classical
  exact if (G.induce (s : Set V)).Connected then x^s.card else 0

def mass (G : SimpleGraph V) (x : ℝ) (s : Finset V) : ℝ :=
  ∑ u ∈ s.powerset, term G x u

/-- Connected-set polynomial evaluated at x. -/
def C [Fintype V] (G : SimpleGraph V) (x : ℝ) : ℝ := mass G x univ

theorem term_map {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (e : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) (x : ℝ) (s : Finset V) :
    term H x (s.map f) = term G x s := by
  classical
  let φ : G.induce (s : Set V) ≃g H.induce (s.map f : Set W) :=
    ⟨Finset.equivMap f s, fun {a b} => e a b⟩
  unfold term
  rw [← φ.connected_iff, card_map]

theorem mass_map {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (e : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) (x : ℝ) (s : Finset V) :
    mass H x (s.map f) = mass G x s := by
  classical
  symm
  apply sum_bij (fun u _ => u.map f)
  · intro u hu
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu))
  · exact fun _ _ _ _ he => map_injective f he
  · intro t ht
    refine ⟨s.filter (fun a => f a ∈ t), mem_powerset.mpr (filter_subset _ _), ?_⟩
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      exact (mem_filter.mp ha).2
    · intro hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_powerset.mp ht hb)
      exact mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, hb⟩, rfl⟩
  · exact fun u _ => (term_map f e x u).symm

end Crossings
