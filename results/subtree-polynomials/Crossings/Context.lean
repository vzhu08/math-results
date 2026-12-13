module

public import Crossings.RootedTree
public import Crossings.Count

@[expose] public section

noncomputable section
namespace Crossings
open Finset SimpleGraph

/-- The contribution of a subset to a connected-set sum with a marked vertex. -/
def localTerm {V : Type} (G : SimpleGraph V) (r v : V) (x c : ℝ) (a : Finset V) : ℝ := by
  classical
  exact atRoot G v x a * (if r ∈ a then 1 + c else 1)

/-- Sum the weights of connected sets through `v`, multiplying by `1 + c` when they
also contain the marked vertex. -/
def localAt (s : RT) (x c : ℝ) (v : s.V) : ℝ :=
  ∑ a ∈ (univ : Finset s.V).powerset, localTerm s.G s.v v x c a

theorem local_zero (s : RT) (x : ℝ) (v : s.V) :
    localAt s x 0 v = rooted s.G v x := by
  classical
  unfold localAt rooted
  apply sum_congr rfl
  intro a _
  simp [localTerm]

private theorem local_mark (s : RT) (x c : ℝ) : localAt s x c s.v = s.R x * (1 + c) := by
  classical
  unfold localAt RT.R rooted
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases h : s.v ∈ a <;> simp [localTerm, atRoot, h]

theorem local_leaf (x c : ℝ) : localAt RT.leaf x c () = x * (1 + c) := by
  change localAt RT.leaf x c RT.leaf.v = _
  rw [local_mark, RT.R_leaf]

open scoped Classical in
private theorem localTerm_left (s t : RT) (x c : ℝ) (v : s.V) (a : Finset s.V)
    (b : Finset t.V) :
    localTerm (bridge s.G t.G s.v t.v) (Sum.inl s.v) (Sum.inl v) x c (a.disjSum b) =
      (if b = ∅ then localTerm s.G s.v v x c a else 0) + (if a = ∅ then (0 : ℝ) else 0) +
        (if s.v ∈ a then localTerm s.G s.v v x c a else 0) * atRoot t.G t.v x b := by
  classical
  simp only [localTerm, atRoot, inl_mem_disjSum, split_term]
  by_cases hv : v ∈ a
  · have ha := ne_empty_of_mem hv
    by_cases hs : s.v ∈ a <;> by_cases hb : b = ∅ <;> by_cases ht : t.v ∈ b <;>
      simp [hv, ha, hs, hb, ht]
    ring
  · simp [hv]

open scoped Classical in
private theorem localTerm_right (s t : RT) (x c : ℝ) (v : t.V) (a : Finset s.V)
    (b : Finset t.V) :
    localTerm (bridge s.G t.G s.v t.v) (Sum.inl s.v) (Sum.inr v) x c (a.disjSum b) =
      (if b = ∅ then (0 : ℝ) else 0) + (if a = ∅ then atRoot t.G v x b else 0) +
        (atRoot s.G s.v x a * (1 + c)) * (if t.v ∈ b then atRoot t.G v x b else 0) := by
  classical
  simp only [localTerm, atRoot, inl_mem_disjSum, inr_mem_disjSum, split_term]
  by_cases hv : v ∈ b
  · have hb := ne_empty_of_mem hv
    by_cases ht : t.v ∈ b <;> by_cases ha : a = ∅ <;> by_cases hs : s.v ∈ a <;>
      simp [hv, ha, ht, hb, hs]
    ring
  · simp [hv]

theorem local_left (s t : RT) (x c : ℝ) (v : s.V) :
    localAt (s.link t) x c (Sum.inl v) = localAt s x (t.R x + c * (1 + t.R x)) v := by
  classical
  unfold localAt
  change (∑ a ∈ (univ : Finset (s.V ⊕ t.V)).powerset,
    localTerm (bridge s.G t.G s.v t.v) (Sum.inl s.v) (Sum.inl v) x c a) = _
  rw [split_sum]
  simp only [localTerm_left s t]
  rw [collapse (localTerm s.G s.v v x c)
    (fun a => if s.v ∈ a then localTerm s.G s.v v x c a else 0)
    (fun _ : Finset t.V => 0) (atRoot t.G t.v x)]
  simp only [sum_const_zero, add_zero]
  change (∑ a ∈ univ.powerset, localTerm s.G s.v v x c a) +
    (∑ a ∈ (univ : Finset s.V).powerset,
      if s.v ∈ a then localTerm s.G s.v v x c a else 0) * t.R x = _
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : s.v ∈ a <;> simp [localTerm, h]
  ring

theorem local_right (s t : RT) (x c : ℝ) (v : t.V) :
    localAt (s.link t) x c (Sum.inr v) = localAt t x (s.R x * (1 + c)) v := by
  classical
  unfold localAt
  change (∑ a ∈ (univ : Finset (s.V ⊕ t.V)).powerset,
    localTerm (bridge s.G t.G s.v t.v) (Sum.inl s.v) (Sum.inr v) x c a) = _
  rw [split_sum]
  simp only [localTerm_right s t]
  rw [collapse (fun _ : Finset s.V => 0) (fun a => atRoot s.G s.v x a * (1 + c))
    (atRoot t.G v x) (fun b => if t.v ∈ b then atRoot t.G v x b else 0)]
  simp only [sum_const_zero, zero_add, ← sum_mul]
  change (∑ b ∈ (univ : Finset t.V).powerset, atRoot t.G v x b) +
    (s.R x * (1 + c)) * (∑ b ∈ (univ : Finset t.V).powerset, if t.v ∈ b then atRoot t.G v x b else 0) = _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : t.v ∈ b <;> simp [localTerm, h]
  ring

end Crossings
