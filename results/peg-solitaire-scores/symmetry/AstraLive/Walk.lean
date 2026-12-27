import AstraLive.Check

namespace SmartGame.Cert

abbrev Priority := Jump → ℝ

def Step (π : Priority) (p q : Nat) : Prop :=
  ∃ j ∈ allowed p, after p j = q ∧ ∀ k ∈ allowed p, π (kind k) ≤ π (kind j)

def Stuck (π : Priority) (p n : Nat) : Prop :=
  ∃ path : List Nat, path.head? = some p ∧ path.length ≤ n+1 ∧
    (∀ pq ∈ path.zip path.tail, Step π pq.1 pq.2) ∧
    ∃ t : Nat, path.getLast? = some t ∧ allowed t = [] ∧ 2 ≤ (holes.filter t.testBit).length

theorem stop_here {π : Priority} {p n : Nat} (h : allowed p = [])
    (ht : 2 ≤ (holes.filter p.testBit).length) : Stuck π p n := by
  exact ⟨[p], rfl, by simp, by simp, p, rfl, h, ht⟩

theorem prepend {π : Priority} {p q n : Nat}
    (h : Step π p q) (hq : Stuck π q n) : Stuck π p (n+1) := by
  obtain ⟨path, hh, hl, hs, ht⟩ := hq
  cases path with
  | nil => contradiction
  | cons r t =>
    have he : r = q := Option.some.inj hh
    subst r
    refine ⟨p :: q :: t, rfl, Nat.succ_le_succ hl, ?_, ?_⟩
    · intro pq hpq
      rcases List.mem_cons.mp hpq with rfl | hm
      · exact h
      · exact hs _ hm
    · rw [List.getLast?_cons_cons]
      exact ht

theorem best_member (f : Nat → ℝ) (xs : List Nat) (h : xs ≠ []) :
    ∃ i ∈ xs, ∀ j ∈ xs, f j ≤ f i := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    obtain ⟨i,hi,hbest⟩ := ih e
    rcases le_total (f a) (f i) with ha | ha
    · refine ⟨i, List.mem_cons_of_mem _ hi, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact ha
      · exact hbest j hm
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact le_rfl
      · exact (hbest j hm).trans ha

theorem covered_by {R : Nat} {xs : List Nat} {k : Nat}
    (h : (unionRows R xs).testBit k = true) :
    ∃ i ∈ xs, (view R i).testBit k = true := by
  induction xs with
  | nil => simp [unionRows] at h
  | cons a l ih =>
    change (view R a ||| unionRows R l).testBit k = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    obtain ⟨i,hi,hr⟩ := ih hl
    exact ⟨i,List.mem_cons_of_mem _ hi,hr⟩

end SmartGame.Cert
