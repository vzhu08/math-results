import AstraLive.YoungRuns1a.Conjecture

/-! Read the restriction literally on one-based labels in each row of the
bijective filling. Maximality is with respect to interval inclusion. -/
namespace YoungRuns1a
namespace Tableau

variable {n : ℕ} (T : Tableau n)

def containsLabel (r : Fin 3) (k : ℕ) : Prop :=
  ∃ c : Fin n, (T.entry (r,c)).val + 1 = k

def interval (r : Fin 3) (l u : ℕ) : Prop :=
  l ≤ u ∧ ∀ k, l ≤ k → k ≤ u → T.containsLabel r k

def maximalRun (r : Fin 3) (l u : ℕ) : Prop :=
  T.interval r l u ∧
  ∀ a b, T.interval r a b → a ≤ l → u ≤ b → a = l ∧ b = u

def runsLong : Prop :=
  ∀ r l u, T.maximalRun r l u → 2 ≤ u + 1 - l

theorem label_word (r : Fin 3) (k : ℕ) :
    T.containsLabel r k ↔ ∃ i : Fin (3*n), T.word i = r ∧ i.val+1 = k := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨T.entry (r,c),by simp [word],hc⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨(T.entry.symm i).2,by simp [word]⟩

theorem runsLong_iff : T.runsLong ↔ NoSingleton T.word := by
  constructor
  · intro h i
    by_contra he
    let k := i.val + 1
    have hs : T.containsLabel (T.word i) k :=
      (T.label_word _ _).mpr ⟨i,rfl,rfl⟩
    have hm : T.maximalRun (T.word i) k k := by
      refine ⟨⟨le_rfl,fun j hj hj' => (le_antisymm hj' hj).symm ▸ hs⟩,?_⟩
      intro a b hab ha hb
      constructor
      · by_contra hne
        obtain ⟨j,hj,hk⟩ := (T.label_word _ _).mp
          (hab.2 (k-1) (by omega) (by omega))
        exact he ⟨j,hj,Or.inl (by unfold k at hk; omega)⟩
      · by_contra hne
        obtain ⟨j,hj,hk⟩ := (T.label_word _ _).mp
          (hab.2 (k+1) (by omega) (by omega))
        exact he ⟨j,hj,Or.inr (by unfold k at hk; omega)⟩
    have := h _ _ _ hm
    omega
  · intro h r l u hm
    have hlu := hm.1.1
    by_contra hshort
    obtain rfl : l = u := by omega
    have hl := hm.1.2 l le_rfl le_rfl
    obtain ⟨i,hi,hk⟩ := (T.label_word _ _).mp hl
    obtain ⟨j,hj,hs⟩ := h i
    have hn := (T.label_word r (j.val+1)).mpr ⟨j,hj.trans hi,rfl⟩
    rcases hs with hs | hs
    · have he : T.interval r (j.val+1) l := by
        refine ⟨by omega,?_⟩
        intro k ha hb
        rcases (show k = j.val+1 ∨ k = l by omega) with rfl|rfl <;> assumption
      have := (hm.2 _ _ he he.1 le_rfl).1
      omega
    · have he : T.interval r l (j.val+1) := by
        refine ⟨by omega,?_⟩
        intro k ha hb
        rcases (show k = l ∨ k = j.val+1 by omega) with rfl|rfl <;> assumption
      have := (hm.2 _ _ he le_rfl he.1).2
      omega

end Tableau

noncomputable def intervalCount (n : ℕ) := Nat.card {T : Tableau n // T.runsLong}

theorem intervalCount_eq_G (n : ℕ) : intervalCount n = G n := by
  unfold intervalCount G RestrictedTableau
  simp only [Tableau.runsLong_iff]

theorem finite_fillings (n : ℕ) : Finite (Tableau n) := by
  refine Finite.of_injective (fun T : Tableau n => ⇑T.entry) ?_
  intro T U h
  exact Tableau.ext (Equiv.ext (congrFun h))

theorem fails_on_tail (h : Conjecture1a) (d N : ℕ) (p : Fin (d+1) → Polynomial ℂ)
    (hp : ∃ i, p i ≠ 0) :
    ∃ n ≥ N, ∑ i, (p i).eval (n : ℂ) * (intervalCount (n + i.val) : ℂ) ≠ 0 := by
  simp only [intervalCount_eq_G]
  by_contra! hall
  exact h ⟨d,N,p,hp,hall⟩

end YoungRuns1a
