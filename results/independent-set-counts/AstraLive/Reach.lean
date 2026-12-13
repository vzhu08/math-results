import AstraLive.Terminals

/-! Every admissible value occurs at a terminal or below a complete block.
Taking unions keeps repeated values harmless. -/

open Finset
namespace Spine.State

def walk (p : ℕ × ℕ) : List ℕ → ℕ
  | [] => p.1
  | a :: l => walk (step a p) l

private theorem walk_append (l : List ℕ) (a : ℕ) (p : ℕ × ℕ) :
    walk p (l ++ [a]) = (step a (l.foldl (fun x j => step j x) p)).1 := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih => exact ih (step j p)

private theorem pair_fold (l : List ℕ) :
    l.reverse.foldl (fun x j => step j x) (1,1) = pair l := by
  induction l with
  | nil => exact pair_nil.symm
  | cons a l ih => rw [List.reverse_cons, List.foldl_append, ih, pair_cons]; rfl

theorem count_walk (l : List ℕ) : walk initial.p l.reverse = count l := by
  cases l with
  | nil => exact congrArg Prod.fst pair_nil.symm
  | cons a l =>
    change walk (1,1) (a :: l).reverse = (pair (a :: l)).1
    rw [List.reverse_cons, walk_append, pair_fold, pair_cons]

theorem walk_ge (p : ℕ × ℕ) (l : List ℕ) : p.1 ≤ walk p l := by
  induction l generalizing p with
  | nil => exact le_rfl
  | cons a l ih =>
    apply le_trans _ (ih (step a p))
    exact le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2^a by positivity)) (Nat.le_add_right _ _)

open Classical in
noncomputable def reach (k N : ℕ) (s : State) : Finset ℕ :=
  {m ∈ Icc 1 N | eligible k N m ∧ ∃ l, walk s.p l = m}

noncomputable def stops (k N : ℕ) (s : State) : Finset ℕ :=
  terminal k N s ∪ (terminal k N s.bare ∪ terminal k N s.bare.bare)

noncomputable def branches (k N : ℕ) (s : State) (i : ℕ) : Finset ℕ :=
  reach k N (s.single i) ∪ (reach k N (s.short i) ∪ reach k N (s.long i))

variable {s : State} {k N m : ℕ}

private theorem digit (h : s.Valid) (i : ℕ) (l : List ℕ)
    (hm : walk s.p ((i+1) :: l) = m) (hu : m ≤ N) : i ∈ range (4+N) := by
  have h0 : 2^(i+1) ≤ walk s.p ((i+1) :: l) := by
    apply le_trans _ (walk_ge (step (i+1) s.p) l)
    exact le_trans (Nat.le_mul_of_pos_right _ h.pos) (Nat.le_add_right _ _)
  have h1 := Nat.lt_two_pow_self (n := i+1)
  rw [mem_range]
  omega

theorem split (h : s.Valid) (k N : ℕ) :
    reach k N s ⊆ stops k N s ∪
      (reach k N s.triple ∪ (range (4+N)).biUnion (branches k N s)) := by
  classical
  intro m hm
  obtain ⟨hint, hel, l, hl⟩ := mem_filter.mp hm
  have done (q : State) (heq : q.p.1 = m) : m ∈ terminal k N q :=
    mem_filter.mpr ⟨mem_singleton.mpr heq.symm, hel⟩
  have more (q : State) (rest : List ℕ) (heq : walk q.p rest = m) : m ∈ reach k N q :=
    mem_filter.mpr ⟨hint, hel, rest, heq⟩
  simp only [stops, mem_union, mem_biUnion, branches]
  rcases l with _ | ⟨_ | i, l⟩
  · exact Or.inl (Or.inl (done s hl))
  · rcases l with _ | ⟨_ | i, l⟩
    · exact Or.inl (Or.inr (Or.inl (done s.bare hl)))
    · rcases l with _ | ⟨_ | i, l⟩
      · exact Or.inl (Or.inr (Or.inr (done s.bare.bare hl)))
      · exact Or.inr (Or.inl (more s.triple l hl))
      · exact Or.inr (Or.inr ⟨i, digit ((h.put 0 0).put 0 0) i l hl hel.1,
          Or.inr (Or.inr (more (s.long i) l hl))⟩)
    · exact Or.inr (Or.inr ⟨i, digit (h.put 0 0) i l hl hel.1,
        Or.inr (Or.inl (more (s.short i) l hl))⟩)
  · exact Or.inr (Or.inr ⟨i, digit h i l hl hel.1, Or.inl (more (s.single i) l hl)⟩)

end Spine.State
